import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.inert'],
	description: 'If bringing a dependency of an inert derived up to date throws, the read throws that exception without evaluating the function (client only: effect roots do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert }) {
		assert.deepEqual(module.run(), ['evaluate', 'thrown boom']);
	}
});
