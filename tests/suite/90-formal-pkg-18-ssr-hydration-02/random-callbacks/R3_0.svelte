<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, log, text, fail } from './h.js';
	import C2 from './C2.svelte';

	const signal = getAbortSignal();
	signal.addEventListener('abort', () => log('abort'));
	let v0 = $state('c&d');
	onDestroy(() => {
		(t('d1', undefined), fail(text('d1 ') + text(t('d1', signal.aborted))));
	});
	let v1 = $state(v0);
	let v2 = $state(text(((v0 = v1), v1)) + text(v0));
</script>

<C2 a={t('e2', v0)} />{#key t('e15', text(v1) + text(text(v1) + text(v1)))}<svelte:element this={t('e16', 'section')} title={t('e17', ((v0 = ((v0 = v1), v2)), ((v2 = v1), v1)))}>{t('e18', (v2 = 'b'))}</svelte:element>{@html t('e19', '<s>h<\/s>')}<svelte:element this={t('e20', 'em')} {...t('e21', { title: 's', lang: 'en' })} class:on={t('e22', false)} style:color={t('e23', 'blue')}>{t('e24', (v0 = ((v1 = v2), v2)))}</svelte:element>{/key}
