import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.pattern.destructuring"],
	description: "Destructuring patterns with nested patterns, defaults, rest elements and brackets inside strings",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>}|1|2|}]</p>"
});
