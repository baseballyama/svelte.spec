import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.rune-conflict', 'markup.ignore.script'],
	description:
		'A svelte-ignore comment in the script suppresses store_rune_conflict (expected failure: the reference emits the warning before it reads the comments)',
	kind: 'compile',
	warnings: []
});
