import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.arguments', 'props.early.spread-precedence'],
	description: 'A spread argument of $props.id() is reported with rune_invalid_spread even when the declaration is also misplaced (destructuring): the spread check precedes the placement check',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
