import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.spring.accessors"],
	description: "Assigning stiffness or damping stores the value clamped to [0, 1]; precision is stored as given",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		const s = new module.Spring(0);
		s.stiffness = 3;
		s.damping = -2;
		s.precision = 100;
		assert.deepEqual([s.stiffness, s.damping, s.precision], [1, 0, 100]);
		s.stiffness = 0.25;
		s.damping = 0.5;
		s.precision = -1;
		assert.deepEqual([s.stiffness, s.damping, s.precision], [0.25, 0.5, -1]);
	},
	testServer({ module, assert }) {
		const s = new module.Spring(0);
		s.stiffness = 3;
		s.damping = -2;
		assert.deepEqual([s.stiffness, s.damping], [1, 0]);
	},
});
