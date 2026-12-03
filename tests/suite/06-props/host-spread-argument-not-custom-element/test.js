import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.arguments', 'props.early.spread-precedence'],
	description: 'A spread argument of $host() is reported with rune_invalid_spread even in a component that is not a custom element: the spread check precedes the placement check',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
