import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member-order"],
	description: "Near miss: a method following a getter of the same name is accepted (the check is order-dependent)",
	kind: 'compile',
	warnings: []
});
