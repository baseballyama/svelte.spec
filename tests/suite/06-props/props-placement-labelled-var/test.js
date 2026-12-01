import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.early.placement-unbraced"],
	description: "A var props declaration that is the body of a labelled statement is accepted",
	kind: 'compile',
	warnings: []
});
