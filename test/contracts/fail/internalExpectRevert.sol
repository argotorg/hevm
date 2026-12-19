// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.18;

import {Test} from "forge-std/Test.sol";

contract InternalExpectRevert is Test {
    error BadValue(uint256 value);
    uint256 value;

    function reject(uint256 x) internal pure {
        revert BadValue(x);
    }

    function prove_match(uint256 x) public {
        vm.expectRevert(abi.encodeWithSelector(BadValue.selector, x));
        reject(x);
    }

    function prove_mismatch(uint256 x) public {
        vm.expectRevert(abi.encodeWithSelector(BadValue.selector, x));
        reject(x == 42 ? 0 : x);
    }

    function prove_missing() public {
        vm.expectRevert();
    }

    function prove_wrongReverter() public {
        vm.expectRevert(address(0xdead));
        reject(1);
    }

    function nested() external {
        vm.expectRevert();
        value = 2;
        reject(2);
    }

    function prove_rollback() public {
        value = 1;
        this.nested();
        assert(value == 1);
    }

    function prove_resume() public {
        this.nested();
        assert(false);
    }
}
