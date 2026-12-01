import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.id.early.placement-unbraced"],
	description: "An exported $props.id() declaration is accepted",
	kind: 'compile',
	warnings: []
});
