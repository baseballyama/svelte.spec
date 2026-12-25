<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, log, text, fail } from './h.js';
	import C3 from './C3.svelte';

	const signal = getAbortSignal();
	signal.addEventListener('abort', () => log('abort'));
	let v0 = $state(text(text('c&d') + text('c&d')) + text('c&d'));
	onDestroy(() => {
		(t('d1', undefined), fail(text('d1 ') + text(t('d1', v0))));
	});
	let v1 = $state(text(v0) + text(text(v0) + text(v0)));
</script>

<C3 {...t('e2', { a: 's' })} /><i title={t('e13', v0)} {...t('e14', { title: 's', lang: 'en' })} data-x={t('e15', 'c&d')}>{t('e16', (v0 = ((v0 = v0), v0)))}</i>
