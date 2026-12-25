<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, log, text, fail } from './h.js';
	import C4 from './C4.svelte';

	const signal = getAbortSignal();
	signal.addEventListener('abort', () => log('abort'));
	let v0 = $state('c&d');
	onDestroy(() => {
		(t('d1', undefined), fail(text('d1 ') + text(t('d1', signal.aborted))));
	});
	let v1 = $state('c&d');
</script>

<C4 a={t('e1', v0)} b={t('e3', (v0 = v0))} />
