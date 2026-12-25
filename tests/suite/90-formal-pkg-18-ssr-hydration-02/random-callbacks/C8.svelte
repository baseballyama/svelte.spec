<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { t, text, fail } from './h.js';

	let { a: v0 = t('e23', 'fa'), b: v1 } = $props();
	let v2 = $state(v1);
	onDestroy(() => {
		(t('d3', undefined), fail(text('d3 ') + text(t('d3', text(v0) + text(v1)))));
	});
</script>

<span>{t('e26', ((v2 = 'x<y'), v0))}</span><i title={t('e27', ((v2 = v1), ((v2 = v1), v2)))} {...t('e28', { title: 's', lang: 'en' })}>{t('e29', 'x<y')}</i><u>{t('e30', (v2 = 'a'))}</u>
