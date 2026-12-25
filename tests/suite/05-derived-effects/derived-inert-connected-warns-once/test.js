import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.inert'],
	description: 'While an effect depends on a derived whose owner was destroyed, only the first read after a write emits derived_inert (client only: effect roots do not run on the server)',
	compileOptions: { dev: true },
	runtimeWarnings: ['derived_inert'],
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert }) {
		assert.deepEqual(module.run(), ['evaluate 1', 1, 1, 1]);
	}
});
