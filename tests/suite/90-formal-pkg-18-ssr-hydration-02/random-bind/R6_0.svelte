<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let v0 = $state(undefined);
</script>

{@html t('e1', '<s>h<\/s>')}{#if t('e2', true)}{#if t('e3', false)}<b>{t('e4', 'a')}</b><b>{t('e5', text(v0) + text('b'))}</b>{:else}<u>{t('e6', text(v0) + text('b'))}</u><i title={t('e7', text(v0) + text(text(v0) + text(v0)))} style:color={t('e8', 'blue')}>{t('e9', v0)}</i><u>{t('e10', 'b')}</u>{/if}{#await t('e11', 'w')}<u>{t('e12', text(text(v0) + text(v0)) + text('x<y'))}</u><u>{t('e13', text(v0) + text(v0))}</u><u>{t('e14', v0)}</u>{:then v1}<i class:on={t('e15', v1)}>{t('e16', 'a')}</i><u>{t('e17', 'x<y')}</u>{/await}{:else if t('e18', false)}<svelte:element this={t('e19', 'section')} title={t('e20', text('b') + text(text(v0) + text(v0)))} {...t('e21', { title: 's', lang: 'en' })}>{t('e22', v0)}</svelte:element>{:else if t('e23', true)}{#snippet s6(v1, v2)}<u>{t('e26', 'a')}</u><u>{t('e27', 'x<y')}</u><u>{t('e28', text(v1) + text('a'))}</u>{/snippet}{@render s6(t('e24', v0), t('e25', 'a'))}<u>{t('e29', 'a')}</u>{/if}
