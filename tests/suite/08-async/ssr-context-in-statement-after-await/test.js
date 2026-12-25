import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.context-restored', 'async.ssr.script'],
	description: 'Server rendering: the component context is restored for the rest of the statement that contains a top-level await, so a function called with the awaited value can read context',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>42 value</p>'
});
