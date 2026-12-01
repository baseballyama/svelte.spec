import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.profile.ssr'],
	description: 'render produces the body and the head of a component',
	kind: 'ssr',
	compileOptions: { runes: true },
	props: { name: 'world' },
	html: '<p>hello world</p>',
	head: '<title>world</title>'
});
