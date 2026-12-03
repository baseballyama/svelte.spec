import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.default-declaration"],
	description: "export default function () {} in the instance script",
	kind: 'compile-error',
	error: { code: "module_illegal_default_export" }
});
