import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.server"],
	description: "Server rendering of a component compiled as a custom element with css: \"injected\" adds no style sheet to the head",
	kind: 'ssr',
	compileOptions: { customElement: true, css: 'injected' },
	html: '<p>x</p>',
	head: ''
});
