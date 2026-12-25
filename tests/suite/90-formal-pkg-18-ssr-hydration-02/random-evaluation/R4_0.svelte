<svelte:options runes />

<script>
	import { t, text, fail } from './h.js';
	import C12 from './C12.svelte';

	let v0 = $state('b');
	let v1 = $state(v0);
</script>

{#await t('e1', new Promise(() => {}))}<u>{t('e2', v1)}</u><u>{t('e3', v0)}</u>{@html t('e4', '<s>h<\/s>')}{:then v2}{#each t('e5', []) as v3}<u>{t('e6', v3)}</u><span class:on={t('e7', true)}>{t('e8', v2)}</span><b title={t('e9', ((v0 = 'x<y'), text(v0) + text(v2)))} data-x={t('e10', 'x<y')} class:on={t('e11', true)} style:color={t('e12', 'red')}>{t('e13', ((v1 = (v1 = v2)), v1))}</b>{:else}{@const v3 = t('e14', v2)}<i title={t('e15', v2)} {...t('e16', { title: 's', lang: 'en' })} class:on={t('e17', v2)}>{t('e18', ((v1 = v1), 'b'))}</i>{/each}<C12 a={t('e20', v1)} />{#if t('e22', false)}<span class:on={t('e23', false)}>{t('e24', v2)}</span>{/if}{/await}<b {...t('e25', { title: 's', lang: 'en' })} style:color={t('e26', 'red')}>{t('e27', ((v0 = fail(v1)), (v1 = v1)))}</b>
