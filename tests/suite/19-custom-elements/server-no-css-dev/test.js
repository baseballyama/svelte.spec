import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.server.no-css', 'ce.server.ordinary'],
	description: 'In development mode, server rendering a custom element component adds no style sheet to the head and renders the template as an ordinary component',
	kind: 'ssr',
	compileOptions: { customElement: true, css: 'injected', dev: true },
	html: '<p class="a">styled</p>',
	head: ''
});
