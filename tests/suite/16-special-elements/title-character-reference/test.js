import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.client', 'svelte-head.title.server'],
	description: 'The title text decodes character references in text and uses expression values as text; the server escapes it',
	kind: 'runtime',
	head: '<title>a &amp; b &lt;&lt;b&gt;&gt;</title>',
	test({ document, assert }) {
		assert.equal(document.title, 'a & b <<b>>');
	}
});
