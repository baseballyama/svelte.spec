import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.forms", "state.field.reactive"],
	description: "Every form of state field is reactive (client only: the server has no effects)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), ['0 0 false 0 0 0 0', '1 1 true 1 1 1 1']);
	}
});
