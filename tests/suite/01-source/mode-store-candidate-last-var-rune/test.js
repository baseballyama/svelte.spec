import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.rune-reference', 'store.sub.rune-declared-by-rune'],
	description: 'When several var declarations declare a name, the last one decides whether it is initialized by a rune call: here it is',
	kind: 'compile',
	warnings: []
});
