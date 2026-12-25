<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t } from './h.js';

	const signal = getAbortSignal();
	onDestroy(() => {
		(t('child 1', signal.aborted), t('child 2', undefined));
	});
	onDestroy(() => {
		t('child, second', undefined);
	});
</script>

<b>{'child'}</b>
