import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.name.missing"],
	description: "A style: directive whose name before the first | is empty is directive_missing_name",
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
