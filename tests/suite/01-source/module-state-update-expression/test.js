import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.module.state-invalid-export"],
	description: "An update expression counts as a reassignment",
	kind: 'compile-error',
	error: { code: "state_invalid_export" }
});
