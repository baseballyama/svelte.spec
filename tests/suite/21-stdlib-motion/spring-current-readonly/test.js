import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.spring.current-readonly","lib.motion.tween.current-readonly"],
	description: "current of Spring and Tween is an accessor without a setter: assigning it in strict code throws a TypeError",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		for (const C of [module.Spring, module.Tween]) {
			const desc = Object.getOwnPropertyDescriptor(C.prototype, 'current');
			assert.equal(typeof desc.get, 'function');
			assert.equal(desc.set, undefined);
			const s = new C(1);
			assert.throws(() => {
				'use strict';
				s.current = 2;
			}, TypeError);
			assert.equal(s.current, 1);
		}
	},
	testServer({ module, assert }) {
		for (const C of [module.Spring, module.Tween]) {
			assert.equal(Object.getOwnPropertyDescriptor(C.prototype, 'current').set, undefined);
		}
	},
});
