import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.derived"],
	description: "export const d = $derived.by(...) in the module script",
	kind: 'compile-error',
	error: { code: "derived_invalid_export" }
});
