import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.state-module-specifier"],
	description: "Exported module state reassigned in an event handler of the template is reassigned in the component",
	kind: 'compile-error',
	error: { code: "state_invalid_export" }
});
