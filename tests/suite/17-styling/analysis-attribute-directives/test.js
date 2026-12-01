import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-directives"],
	description: "bind: provides the bound attribute and style: provides the style attribute",
	kind: 'compile',
	warnings: []
});
