import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.output.order', 'api.hydratable.server.script'],
	description: 'The head starts with the hydratable script, then svelte:head content, then the title, then injected styles',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>hello</p>',
	testServer({ head, assert }) {
		// parsed, not matched as text
		const template = document.createElement('template');
		template.innerHTML = head;
		const tags = [...template.content.children].map((e) => e.localName);
		assert.deepEqual(tags, ['script', 'meta', 'title', 'style']);
	}
});
