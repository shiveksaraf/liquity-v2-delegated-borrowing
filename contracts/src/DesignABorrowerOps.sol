// SPDX-License-Identifier: MIT
pragma solidity 0.8.24;

import {LiquityV2Constants} from "./LiquityV2Constants.sol";
import {LiquityV2CoreBase} from "./LiquityV2CoreBase.sol";

contract DesignABorrowerOps is LiquityV2CoreBase {
    constructor(uint256 _initialCollPrice) LiquityV2CoreBase(_initialCollPrice) {}

    function _computePrematureRateFee(
        uint256 _debt,
        uint256 _oldRate,
        uint256 _newRate,
        uint256,
        TroveChange memory _change
    ) internal view override returns (uint256) {
        if (_newRate > _oldRate) {
            return calcInterest(_debt * (_newRate - _oldRate), LiquityV2Constants.UPFRONT_INTEREST_PERIOD);
        }
        uint256 avgInterestRate = getNewApproxAvgInterestRateFromTroveChange(_change);
        return calcUpfrontFee(_debt, avgInterestRate);
    }
}
