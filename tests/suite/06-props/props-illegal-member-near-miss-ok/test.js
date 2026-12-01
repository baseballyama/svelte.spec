import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.early.illegal-member"],
	description: "Computed access, a single $ prefix, and member access on a prop binding are not affected by props_illegal_name",
	kind: 'compile',
	warnings: []
});
