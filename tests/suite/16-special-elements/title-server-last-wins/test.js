import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.server'],
	description: 'Only the last title rendered is output, after the other head content; the head of main is rendered before the template that renders A',
	kind: 'ssr',
	html: '',
	head: '<meta name="spec-main"><meta name="spec-a"><title>from A</title>'
});
