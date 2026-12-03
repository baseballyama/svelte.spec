import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.state-module-specifier"],
	description: "An update expression (a++) is a reassignment",
	kind: 'compile-error',
	error: { code: "state_invalid_export" }
});
