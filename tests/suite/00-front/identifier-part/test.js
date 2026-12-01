import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.part"],
	description: "Identifier parts may be ID_Continue code points, $, U+200C or U+200D",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<span>0</span><span>0</span><span>0</span><span>0</span>"
});
