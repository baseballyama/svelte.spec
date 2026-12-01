import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.state-reassigned"],
	description: "An exported $state declaration that is reassigned, in the instance script: state_invalid_export is checked before legacy_export_invalid",
	kind: 'compile-error',
	error: { code: "state_invalid_export" }
});
