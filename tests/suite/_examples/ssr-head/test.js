import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.ssr'],
	description: 'Server rendering produces body and head',
	kind: 'ssr',
	props: { title: 'Hello' },
	html: '<h1>Hello</h1>',
	head: '<title>Hello</title>'
});
