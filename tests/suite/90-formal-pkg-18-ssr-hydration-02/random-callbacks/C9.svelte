<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t } from './h.js';

	let { a: v0, b: v1 } = $props();
	const signal = getAbortSignal();
	let v2 = $state('a');
	onDestroy(() => {
		(t('d4', undefined), t('d4', signal.aborted));
	});
</script>

<u>{t('e35', (v2 = 'x<y'))}</u>
