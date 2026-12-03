import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.state-reassigned"],
	description: "An exported $state.raw declaration that is reassigned, in the instance script",
	kind: 'compile-error',
	error: { code: "state_invalid_export" }
});
