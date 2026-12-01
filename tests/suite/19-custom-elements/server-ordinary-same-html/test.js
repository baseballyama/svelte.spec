import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.server.ordinary"],
	description: "Server rendering a custom element component produces the HTML of an ordinary component (no shadow root, no template element)",
	kind: 'ssr',
	compileOptions: { customElement: true },
	html: '<p>hello svelte</p> <i>fallback</i>'
});
