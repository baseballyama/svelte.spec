import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "General siblings with nested each blocks (ported from the reference test css/general-siblings-combinator-each-nested)",
	kind: 'compile',
	warnings: []
});
