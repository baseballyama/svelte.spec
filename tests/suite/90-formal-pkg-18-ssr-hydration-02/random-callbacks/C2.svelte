<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let { a: v0 = t('e1', 'fa') } = $props();
	let v1 = $state(v0);
</script>

{#key t('e3', text(v1) + text(((v1 = v0), v0)))}<u>{t('e4', v1)}</u><u>{t('e5', ((v1 = v0), v1))}</u><u>{t('e6', v1)}</u>{/key}{#await t('e7', 'w')}<u>{t('e8', ((v1 = text(v1) + text(v0)), (v1 = v1)))}</u>{:then v2}{@const v3 = t('e9', ((v1 = 'b'), text(v1) + text(v0)))}<u>{t('e10', v1)}</u><u>{t('e11', text((v1 = v3)) + text(v0))}</u><span class:on={t('e12', true)} style:color={t('e13', 'red')}>{t('e14', text(v3) + text(v1))}</span>{/await}
