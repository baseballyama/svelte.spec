import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.module.store-subscription","source.module.dollar-global"],
	description: "Near miss: $foo where foo is declared only inside a function is a global reference, not a store subscription",
	kind: "compile",
	warnings: [],
});
