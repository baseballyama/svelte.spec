import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.early.placement","props.early.placement-unbraced"],
	description: "A var props declaration that is the body of an if statement without a block is accepted (no new scope)",
	kind: 'compile',
	warnings: []
});
