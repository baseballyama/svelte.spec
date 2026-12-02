import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary'],
	description: 'An exception thrown by a script step after a top-level await is passed to the nearest error boundary, and the rest of the content is not shown (client only: without transformError the server rethrows)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed: oops</p>');
	}
});
