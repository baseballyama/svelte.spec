<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, text, fail } from './h.js';

	const signal = getAbortSignal();
	onDestroy(() => {
		t('in the callback', undefined);
	});
	onDestroy(() => {
		(t('state', undefined), fail(text('aborted: ') + text(signal.aborted)));
	});
</script>

{signal.aborted}
