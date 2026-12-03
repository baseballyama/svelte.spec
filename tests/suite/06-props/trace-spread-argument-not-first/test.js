import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.arguments', 'props.early.spread-precedence'],
	description: 'A spread argument of $inspect.trace() is reported with rune_invalid_spread even when the call is not the first statement of the function: the spread check precedes the placement check',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
