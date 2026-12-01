import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.identifier.reserved-prefix"],
	description: "Names that merely start with a reserved word are identifiers",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<span>0</span><span>0</span><span>0</span><span>0</span><span>n</span><span>t</span>"
});
