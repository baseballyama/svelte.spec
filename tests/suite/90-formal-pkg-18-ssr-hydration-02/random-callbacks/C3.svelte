<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, text } from './h.js';

	let { a: v0 = t('e1', 'fa') } = $props();
	const signal = getAbortSignal();
	let v1 = $state(v0);
	onDestroy(() => {
		(t('d2', undefined), t('d2', signal.aborted));
	});
	let v2 = $state(v1);
	let v3 = $state(v2);
	onDestroy(() => {
		(t('d3', undefined), t('d3', signal.aborted));
	});
</script>

{#each t('e3', ['p']) as v4}<i title={t('e4', text(((v1 = v0), v2)) + text(text(v2) + text(v0)))}>{t('e5', v1)}</i><b title={t('e6', ((v3 = 'a'), 'a'))}>{t('e7', text(v1) + text(v3))}</b>{/each}<svelte:element this={t('e8', undefined)} title={t('e9', text(((v2 = v0), v1)) + text(text(v0) + text(v2)))} data-x={t('e10', v2)} class:on={t('e11', false)}>{t('e12', v2)}</svelte:element>
