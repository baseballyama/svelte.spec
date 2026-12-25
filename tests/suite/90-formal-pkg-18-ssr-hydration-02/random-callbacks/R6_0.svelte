<svelte:options runes />

<script>
	import { onDestroy, getAbortSignal } from 'svelte';
	import { t, log, text, fail } from './h.js';

	const signal = getAbortSignal();
	signal.addEventListener('abort', () => log('abort'));
	let v0 = $state(['o']);
	onDestroy(() => {
		(t('d1', undefined), t('d1', signal.aborted));
	});
	let v1 = $state(text(v0) + text('x<y'));
	onDestroy(() => {
		(t('d2', undefined), fail(text('d2 ') + text(t('d2', signal.aborted))));
	});
</script>

<u>{t('e1', text(v1) + text((v1 = v1)))}</u>
