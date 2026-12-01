import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.module-script"],
	description: "state_invalid_export applies in the module script of a component",
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
