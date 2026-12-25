<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, text } from './h.js';

	let { a: v0, b: v1 } = $props();
	const signal = getAbortSignal();
	let v2 = $state('a');
	let v3 = $state(v0);
	onDestroy(() => {
		(t('d2', undefined), t('d2', signal.aborted));
	});
	let v4 = $state(['o']);
</script>

<u>{t('e6', text(v4) + text(v1))}</u><i title={t('e7', text('c&d') + text(text(v3) + text(v1)))}>{t('e8', text(v4) + text('b'))}</i><u>{t('e9', v0)}</u>
