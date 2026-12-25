<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { t, text } from './h.js';

	let { a: v0 } = $props();
	let v1 = $state(v0);
	onDestroy(() => {
		(t('d6', undefined), t('d6', ((v1 = v1), v0)));
	});
</script>

<b title={t('e52', (v1 = text(v1) + text(v0)))} {...t('e53', { title: 's', lang: 'en' })}>{t('e54', text('c&d') + text('b'))}</b><u>{t('e55', v1)}</u><u>{t('e56', (v1 = v1))}</u>
