import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-directives"],
	description: "bind:open provides the open attribute (ported from the reference test css/attribute-selector-bind)",
	kind: 'compile',
	warnings: []
});
