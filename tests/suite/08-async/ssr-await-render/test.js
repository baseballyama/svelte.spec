import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.await-render'],
	description: 'Awaiting render() produces the HTML with every await expression outside pending boundaries resolved',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<h1>title</h1><p>hello</p>'
});
