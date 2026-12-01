import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.output.order', 'api.hydratable.server.script'],
	description: 'The head starts with the hydratable script, then svelte:head content, then the title, then injected styles',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>hello</p>',
	testServer({ head, assert }) {
		const tags = [...head.matchAll(/<(script|meta|title|style)\b/g)].map((m) => m[1]);
		assert.deepEqual(tags, ['script', 'meta', 'title', 'style']);
	}
});
