import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.only-if-pending'],
	description: 'Effects inside a boundary with a pending snippet but without pending work run at mount, since the content is shown immediately',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '',

	async test({ assert, logs }) {
		assert.deepEqual(logs, ['hello from child']);
	}
});
