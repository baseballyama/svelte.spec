import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.context-restored', 'async.ssr.script'],
	description: 'Server rendering: after a top-level await getContext works, and context set before the await reaches children',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>value</p><span>set before await</span>'
});
