import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.placement', 'effect.placement.ts'],
	description: 'TypeScript non-null assertions, satisfies expressions and type assertions around an effect rune call in statement position are ignored by the placement check',
	kind: 'compile',
	warnings: []
});
