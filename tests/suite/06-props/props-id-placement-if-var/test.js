import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.id.early.placement","props.id.early.placement-unbraced"],
	description: "A var $props.id() declaration that is the body of an if statement without a block is accepted",
	kind: 'compile',
	warnings: []
});
