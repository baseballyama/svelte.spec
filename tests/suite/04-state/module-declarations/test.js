import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.module.declarations"],
	description: "Svelte modules can declare state in functions and classes and react to it (client only: the server has no effects)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), ['0 false', '1 true']);
	}
});
