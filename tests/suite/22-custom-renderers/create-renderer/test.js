import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.module.create-renderer'],
	description: 'createRenderer returns its argument (client only: the server counterpart is tested by renderer-module-on-server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert }) {
		const object = { createFragment() {} };
		assert.equal(module.createRenderer(object), object);
	}
});
