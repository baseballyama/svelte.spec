<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let { a: v0, b: v1 = t('e6', 'fb') } = $props();
	let v2 = $state(text(text(v0) + text(v1)) + text(v1));
</script>

<i title={t('e8', 'x<y')} style:color={t('e9', 'red')}>{t('e10', v0)}</i><span title={t('e11', (v2 = text(v1) + text(v0)))} style:color={t('e12', 'blue')}>{t('e13', v2)}</span><u>{t('e14', text(text(v2) + text(v0)) + text(v0))}</u>
