import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'A reactive assignment to a member expression declares nothing',
	kind: 'ssr',
	html: '<p>1</p>'
});
