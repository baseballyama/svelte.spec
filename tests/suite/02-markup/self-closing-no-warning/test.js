import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.warning.self-closing"],
	description: "Void, SVG and MathML elements (also with a prefix) may be self-closing without a warning",
	kind: "compile",
	warnings: []
});
