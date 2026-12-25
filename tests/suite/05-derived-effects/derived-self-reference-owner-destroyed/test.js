import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.self-reference'],
	description: 'A derived that destroys its own owner and then reads itself gets its last value, with derived_inert (client only: effect roots do not run on the server)',
	compileOptions: { dev: true },
	runtimeWarnings: ['derived_inert'],
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert }) {
		assert.deepEqual(module.run(), ['first', 'self first']);
	}
});
