<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, text } from './h.js';
	import C7 from './C7.svelte';

	let { a: v0 = t('e1', 'fa'), b: v1 } = $props();
	const signal = getAbortSignal();
	let v2 = $state('a');
	let v3 = $state(v2);
	onDestroy(() => {
		(t('d1', undefined), t('d1', (v3 = v2)));
	});
	let v4 = $state(((v2 = v3), (v2 = v0)));
	onDestroy(() => {
		(t('d2', undefined), t('d2', signal.aborted));
	});
</script>

{@html t('e4', '<s>h<\/s>')}<C7 a={t('e5', ((v3 = v1), text(v2) + text(v2)))} b={t('e7', (v4 = (v4 = v4)))} />
