import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-body.attributes"],
	description: "A text-valued on attribute on svelte:body is rejected",
	kind: 'compile-error',
	error: { code: 'svelte_body_illegal_attribute' }
});
