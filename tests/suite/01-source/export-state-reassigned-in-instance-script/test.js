import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.state-reassigned"],
	description: "Exported module state reassigned in the instance script is reassigned in the component",
	kind: 'compile-error',
	error: { code: "state_invalid_export" }
});
