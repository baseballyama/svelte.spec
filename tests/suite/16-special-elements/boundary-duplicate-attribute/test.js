import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-boundary.attributes-ok"],
	description: "Duplicate boundary attributes are rejected with attribute_duplicate",
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
