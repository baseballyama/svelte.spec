import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.syntax"],
	description: "An unterminated special element is rejected",
	kind: 'compile-error',
	error: { code: 'block_unclosed' }
});
