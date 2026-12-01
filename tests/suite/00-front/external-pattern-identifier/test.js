import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.pattern.identifier"],
	description: "An identifier pattern binds the item",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>xy</p>"
});
