import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.case-sensitive"],
	description: "Reserved words are compared case-sensitively",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<span>0</span><span>0</span><span>T</span>"
});
