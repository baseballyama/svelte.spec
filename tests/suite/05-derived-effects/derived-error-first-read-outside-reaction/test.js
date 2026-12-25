import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.error'],
	description: 'A derived whose first evaluation threw outside any reaction, and that an effect reads later, is evaluated again after a dependency changes, and the effect runs again (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert }) {
		assert.deepEqual(module.run(), ['error 1', ['effect', 'error 1'], 0, ['effect', 0]]);
	}
});
