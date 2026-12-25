import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.store-candidate', 'store.sub.rune-conflict'],
	description: 'When several var declarations declare a name, the last one decides whether it is initialized by a rune call: here it is not',
	kind: 'compile',
	warnings: ['store_rune_conflict']
});
