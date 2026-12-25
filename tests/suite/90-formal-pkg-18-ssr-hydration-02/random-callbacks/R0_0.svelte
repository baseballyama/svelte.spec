<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, log, text, push } from './h.js';

	const signal = getAbortSignal();
	signal.addEventListener('abort', () => log('abort'));
	let v0 = $state(['o']);
	let v1 = $state('x<y');
	onDestroy(() => {
		(t('d1', undefined), t('d1', signal.aborted));
	});
	let v2 = $state('c&d');
	onDestroy(() => {
		(t('d2', undefined), t('d2', v1));
	});
</script>

{#key t('e1', text(v0) + text(v1))}<span title={t('e2', v1)} {...t('e3', { title: 's', lang: 'en' })} class:on={t('e4', false)} style:color={t('e5', 'red')}>{t('e6', text((push(v0, v2), v2)) + text(v1))}</span>{/key}
