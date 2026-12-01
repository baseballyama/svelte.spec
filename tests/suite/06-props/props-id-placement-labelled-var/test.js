import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.id.early.placement-unbraced"],
	description: "A var $props.id() declaration that is the body of a labelled statement is accepted",
	kind: 'compile',
	warnings: []
});
