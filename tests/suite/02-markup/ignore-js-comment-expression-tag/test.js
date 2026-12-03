import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.script'],
	description: 'A JavaScript svelte-ignore comment at the start of an expression tag suppresses the warning for the (parenthesized) expression it precedes, and not for the next tag',
	kind: 'compile-warning',
	warnings: ['perf_avoid_nested_class']
});
