import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.early.placement-unbraced"],
	description: "An exported props declaration is accepted",
	kind: 'compile',
	warnings: []
});
