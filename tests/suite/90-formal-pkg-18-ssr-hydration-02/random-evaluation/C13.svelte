<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let { a: v0 = t('e7', 'fa'), b: v1 = t('e9', 'fb') } = $props();
	let v2 = $state('x<y');
	let v3 = $state('x<y');
</script>

<i {...t('e11', { title: 's', lang: 'en' })} style:color={t('e12', 'red')}>{t('e13', ((v3 = 'x<y'), text(v0) + text(v0)))}</i><u>{t('e14', 'a')}</u>
