import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.output.markers'],
	description: 'Apart from comments, the server output of blocks, components, {@html}, snippets and svelte:element is exactly the specified HTML',
	kind: 'ssr',
	html: '<ul><li data-has-id="true">1</li><li data-has-id="true">2</li></ul> <b>bold</b> <i>snip</i> <section>text</section>',
	testServer({ html, assert }) {
		const without_comments = html.replace(/<!--[\s\S]*?-->/g, '');
		assert.ok(!/<!--/.test(without_comments));
		assert.ok(!/svelte|\[|\]/.test(without_comments.replace(/<[^>]*>/g, '').replace(/bold|snip|text|1|2/g, '').trim()));
	}
});
