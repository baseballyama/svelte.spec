import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.not","css.unused.global"],
	description: ":not(...) combined with :global(...) (ported from the reference test css/not-selector-global)",
	kind: 'compile',
	warnings: []
});
