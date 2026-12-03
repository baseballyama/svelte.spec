import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.spread', 'props.early.spread-precedence'],
	description: 'A spread argument of $props() is reported with rune_invalid_spread even when the call is also misplaced (inside a function): the spread check precedes the placement check',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
