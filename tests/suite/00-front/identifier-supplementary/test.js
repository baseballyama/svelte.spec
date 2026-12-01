import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.supplementary","notation.identifier.start","notation.identifier.part"],
	description: "Code points outside the BMP with ID_Start / ID_Continue are accepted in identifiers",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<span>0</span><span>0</span>"
});
