import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.inline-class"],
	description: "new class at the top level of the module script does not warn (port of validator/inline-new-class-5)",
	kind: 'compile',
	warnings: []
});
