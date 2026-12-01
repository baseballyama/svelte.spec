import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.syntax"],
	description: "A / followed by white space and > does not end a special element",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
