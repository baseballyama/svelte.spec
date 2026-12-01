import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.server.no-css"],
	description: "Server rendering a custom element component adds no style sheet to the head, even with css: \"injected\"",
	kind: 'ssr',
	compileOptions: { customElement: true, css: 'injected' },
	html: '<p>styled</p>',
	head: ''
});
