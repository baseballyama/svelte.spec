import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.server'],
	description: 'A title after title elements rendered by an if block and an each block is the only one output',
	kind: 'ssr',
	html: '',
	head: '<title>C</title>'
});
