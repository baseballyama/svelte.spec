import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.spring.defaults"],
	description: "A new Spring has current and target equal to its value, stiffness 0.15, damping 0.8, precision 0.01",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		const value = { a: 1 };
		const s = new module.Spring(value);
		assert.equal(s.current, value);
		assert.equal(s.target, value);
		assert.equal(s.stiffness, 0.15);
		assert.equal(s.damping, 0.8);
		assert.equal(s.precision, 0.01);
		assert.throws(() => module.Spring(1), TypeError);
	},
	testServer({ module, assert }) {
		const s = new module.Spring(5);
		assert.equal(s.current, 5);
		assert.equal(s.target, 5);
		assert.equal(s.stiffness, 0.15);
		assert.equal(s.damping, 0.8);
		assert.equal(s.precision, 0.01);
	},
});
