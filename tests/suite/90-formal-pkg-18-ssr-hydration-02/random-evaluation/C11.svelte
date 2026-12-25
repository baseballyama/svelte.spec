<svelte:options runes />

<script>
	import { t } from './h.js';

	let { a: v0, b: v1 = t('e97', 'fb') } = $props();
	let v2 = $state(v0);
</script>

<b {...t('e99', { title: 's', lang: 'en' })} class:on={t('e100', false)}>{t('e101', (v2 = v0))}</b>
