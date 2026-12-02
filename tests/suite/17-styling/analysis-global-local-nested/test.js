import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting","css.unused.global"],
	description: "A :global(...) rule nested in a local rule, and a local rule nested in a :global(...) rule (ported from the reference test css/global-local-nested)",
	kind: 'compile',
	warnings: []
});
