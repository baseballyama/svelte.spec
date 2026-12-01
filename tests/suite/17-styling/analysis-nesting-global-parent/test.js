import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting-global-parent"],
	description: "Nested selectors starting with & inside a rule with a global selector are used even if no element matches them",
	kind: 'compile',
	warnings: []
});
