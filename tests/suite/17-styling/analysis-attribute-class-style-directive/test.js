import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-directives","css.analysis.class-directive"],
	description: "A class: directive provides the class attribute and a style: directive the style attribute (ported from the reference test css/attribute-selector-matches-derictive)",
	kind: 'compile',
	warnings: []
});
