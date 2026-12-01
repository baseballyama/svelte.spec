import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.state-invalid-export"],
	description: "Exporting reassigned state with a declaration",
	kind: 'compile-error',
	error: { code: "state_invalid_export" }
});
