// SPDX-License-Identifier: MIT
pragma solidity ^0.8.19;

interface Assumptions {
    function assume(bool) external;
}

contract BoundedSetup {
    bool public constant IS_TEST = true;
    uint256 sum;

    function setUp() public {
        uint256 n = uint160(msg.sender) & 0xff;
        Assumptions(address(uint160(uint256(keccak256("hevm cheat code"))))).assume(n <= 2);
        for (uint256 i = 0; i < n; ++i) sum += i;
    }

    function prove_sum() public view { assert(sum <= 1); }
}
