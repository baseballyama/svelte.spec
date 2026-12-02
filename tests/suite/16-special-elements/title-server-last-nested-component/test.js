import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.server'],
	description: 'A title after a component that renders its own title, inside svelte:head, is the only one output',
	kind: 'ssr',
	html: '',
	head: '<title>B</title>'
});
