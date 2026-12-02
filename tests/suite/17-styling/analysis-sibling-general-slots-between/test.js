import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "Elements in the fallback content of slots are general siblings (ported from the reference test css/general-siblings-combinator-slots-between)",
	kind: 'compile',
	warnings: []
});
