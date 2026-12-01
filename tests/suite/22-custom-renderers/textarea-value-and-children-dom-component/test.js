import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.textarea"],
	description: "A textarea with both a value attribute and children is an error in a component that renders to the DOM",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: true } },
	error: { code: 'textarea_invalid_content' }
});
