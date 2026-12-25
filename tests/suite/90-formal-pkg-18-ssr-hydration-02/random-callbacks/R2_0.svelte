<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, log, text, fail } from './h.js';
	import C1 from './C1.svelte';

	const signal = getAbortSignal();
	signal.addEventListener('abort', () => log('abort'));
	let v0 = $state('a');
	onDestroy(() => {
		(t('d1', undefined), t('d1', (v0 = v0)));
	});
	let v1 = $state(v0);
	onDestroy(() => {
		(t('d2', undefined), t('d2', (v1 = v1)));
	});
	let v2 = $state(['o']);
	onDestroy(() => {
		(t('d3', undefined), fail(text('d3 ') + text(t('d3', text(v2) + text(v0)))));
	});
</script>

<C1 a={t('e2', (v1 = (v1 = v1)))} />
