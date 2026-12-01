import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.global-reference"],
	description: "In a module, references to $$props, $$restProps and $$slots are not rejected",
	kind: 'compile',
});
