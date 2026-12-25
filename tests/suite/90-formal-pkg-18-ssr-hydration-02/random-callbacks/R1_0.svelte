<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, log, text, fail } from './h.js';

	const signal = getAbortSignal();
	signal.addEventListener('abort', () => log('abort'));
	let v0 = $state(['o']);
	let v1 = $state(text(v0) + text('x<y'));
	onDestroy(() => {
		(t('d1', undefined), fail(text('d1 ') + text(t('d1', signal.aborted))));
	});
</script>

{#await t('e1', new Promise(() => {}))}<u>{t('e2', v1)}</u>{:then v2}{@const v3 = t('e3', ((v1 = v2), v1))}{@html t('e4', '<s>h<\/s>')}{/await}
