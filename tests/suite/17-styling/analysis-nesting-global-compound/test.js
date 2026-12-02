import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting","css.analysis.nesting-global-parent"],
	description: "A nesting selector compounded with :global(...), and nested in a global rule (ported from the reference test css/global-with-nesting)",
	kind: 'compile',
	warnings: []
});
