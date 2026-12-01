import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.equality.strict"],
	description: "State uses strict equality: assigning an equal primitive or the same proxy does not re-run effects, NaN does, -0 after +0 does not (client only: the server has no effects)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), ['n NaN']);
	}
});
