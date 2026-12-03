import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.module.dollar-dollar"],
	description: "A reference to $$props is excluded from global_reference_invalid (near miss)",
	kind: 'compile',
	warnings: []
});
