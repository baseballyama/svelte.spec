import { defineTest } from '#harness';

export default defineTest({
	spec: ["class.name.missing"],
	description: "A class: directive whose name before the first | is empty is directive_missing_name",
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
