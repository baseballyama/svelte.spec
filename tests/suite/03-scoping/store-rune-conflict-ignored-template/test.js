import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.rune-conflict', 'markup.ignore.suppress'],
	description:
		'A svelte-ignore comment before an element suppresses store_rune_conflict in its content (expected failure: the reference emits the warning before it reads the comments)',
	kind: 'compile',
	warnings: []
});
