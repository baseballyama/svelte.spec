<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, log } from './h.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	const signal = getAbortSignal();
	signal.addEventListener('abort', () => log('abort'));
	onDestroy(() => {
		t('root', undefined);
	});
	let v0 = $state(signal.aborted);
	(t('init', undefined), v0);
</script>

{'a'}<C1 /><C2 />
