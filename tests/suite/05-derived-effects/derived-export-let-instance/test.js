import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.export"],
	description: "export let of a derived in a component instance script is rejected with derived_invalid_export",
	kind: 'compile-error',
	error: { code: 'derived_invalid_export' }
});
