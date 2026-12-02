import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.order'],
	description: 'Head content of several components is placed in document order regardless of the order in which their awaits settle, so the title rendered last in document order is the one that is kept',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '',
	head: '<title>B</title>'
});
