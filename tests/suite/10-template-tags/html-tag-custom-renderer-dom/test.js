import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.custom-renderer"],
	description: "An HTML tag is accepted when the custom renderer feature is enabled but the component renders to the DOM",
	kind: "compile",
	compileOptions: {"experimental":{"customRenderer":true}},
	warnings: []
});
