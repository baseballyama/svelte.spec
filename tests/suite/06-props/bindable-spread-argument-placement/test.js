import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.arguments', 'props.early.spread-precedence'],
	description: 'A spread argument of $bindable() is reported with rune_invalid_spread even when the call is also misplaced (a plain variable initializer): the spread check precedes the location check',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
