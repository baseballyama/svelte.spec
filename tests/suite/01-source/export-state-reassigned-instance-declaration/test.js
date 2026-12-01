import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.state-reassigned"],
	description: "An exported $state declaration that is reassigned, in the instance script (export var, so that legacy_export_invalid does not apply)",
	kind: "compile-error",
	error: {"code":"state_invalid_export"},
});
