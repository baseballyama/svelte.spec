import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.spread', 'props.early.spread-precedence'],
	description: 'A spread argument of $props() in the module script is reported with rune_invalid_spread, not props_invalid_placement: the spread check precedes the placement check',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
