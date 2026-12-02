import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.server'],
	description: 'Of two sibling title elements, only the second is output, after the other head content',
	kind: 'ssr',
	html: '',
	head: '<meta name="spec-x"><title>B</title>'
});
