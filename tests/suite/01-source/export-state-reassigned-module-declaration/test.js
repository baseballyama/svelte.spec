import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.state-reassigned"],
	description: "export let a = $state(0) reassigned, in the module script",
	kind: 'compile-error',
	error: { code: "state_invalid_export" }
});
