import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.error-rejects', 'async.ssr.error-failed'],
	description: 'During asynchronous server rendering a rejection outside any boundary rejects the promise of render() with the rejection reason, even when transformError is given and another rejection is handled by a boundary',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ assert, module }) {
		assert.equal(await module.with_transform(), 'rejected outside');
	}
});
