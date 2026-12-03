import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.spring.options"],
	description: "Spring options are used when they are Numbers (stiffness and damping clamped to [0, 1], precision not clamped) and ignored otherwise",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		const a = new module.Spring(0, { stiffness: 2, damping: -1, precision: 5 });
		assert.deepEqual([a.stiffness, a.damping, a.precision], [1, 0, 5]);
		const b = new module.Spring(0, { stiffness: 0.3, damping: 0.4, precision: -2 });
		assert.deepEqual([b.stiffness, b.damping, b.precision], [0.3, 0.4, -2]);
		const c = new module.Spring(0, { stiffness: '0.5', damping: null, precision: true });
		assert.deepEqual([c.stiffness, c.damping, c.precision], [0.15, 0.8, 0.01]);
	},
	testServer({ module, assert }) {
		const a = new module.Spring(0, { stiffness: 2, damping: -1, precision: 5 });
		assert.deepEqual([a.stiffness, a.damping, a.precision], [1, 0, 5]);
	},
});
