import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.snippet"],
	description: "The module script may export a top-level snippet that only references module-level bindings",
	kind: 'compile',
	warnings: []
});
