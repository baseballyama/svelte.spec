import { defineTest } from '#harness';

export default defineTest({
spec: ["source.tla.module-script"],
	description: "Top-level await in the module script needs no option",
	kind: 'compile',
	warnings: []
});
