// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Longer than the default --keccak-distance.
contract ArrayLongPass {
    bool public constant IS_TEST = true;
    uint256[] items;
    mapping(address => uint256) balance;

    function setUp() public {
        assembly { sstore(items.slot, 1000) }
    }

    function prove_mapping_unchanged(uint256 i, address a, uint256 v) public {
        balance[a] = 7;
        items[i] = v;
        assert(balance[a] == 7);
    }
}
