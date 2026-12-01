import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.directives-allowed"],
	description: "let: is not accepted on svelte:window",
	kind: 'compile-error',
	error: { code: 'let_directive_invalid_placement' }
});
