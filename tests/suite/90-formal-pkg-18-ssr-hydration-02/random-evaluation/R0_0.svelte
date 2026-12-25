<svelte:options runes />

<script>
	import { t, text, fail } from './h.js';
	import C2 from './C2.svelte';

	let v0 = $state(text('x<y') + text(text('b') + text('x<y')));
</script>

{#each t('e1', ['p']) as v1}{#snippet s1(v2, v3)}<span>{t('e4', (v0 = (v0 = v2)))}</span><u>{t('e5', text(v2) + text(v2))}</u>{/snippet}{@render s1(t('e2', text(v1) + text(v0)), t('e3', v0))}<svelte:boundary><u>{t('e6', v1)}</u><i class:on={t('e7', false)} style:color={t('e8', 'blue')}>{t('e9', ((v0 = (v0 = v1)), ((v0 = v1), v1)))}</i>{fail('F')}{#snippet failed(v2)}<i>{v2}</i>{/snippet}</svelte:boundary><C2 a={t('e11', 'b')} />{/each}<svelte:boundary><svelte:element this={t('e13', 'em')} class:on={t('e14', false)}>{t('e15', (v0 = ((v0 = v0), v0)))}</svelte:element><svelte:boundary><span title={t('e16', ((v0 = text(v0) + text(v0)), text(v0) + text(v0)))}>{t('e17', fail(v0))}</span><span class:on={t('e18', ((v0 = 'b'), v0))} style:color={t('e19', 'blue')}>{t('e20', v0)}</span><span class:on={t('e21', true)} style:color={t('e22', 'blue')}>{t('e23', text(v0) + text(v0))}</span></svelte:boundary>{#await t('e24', 'w')}<span title={t('e25', ((v0 = 'a'), v0))} {...t('e26', { title: 's', lang: 'en' })}>{t('e27', (v0 = (v0 = v0)))}</span>{:then v1}<u>{t('e28', (v0 = text(v1) + text(v0)))}</u><i class:on={t('e29', false)}>{t('e30', text(v0) + text(v0))}</i><span>{t('e31', text(v0) + text('c&d'))}</span>{/await}{#snippet failed(v1)}{@const v2 = t('e32', (v0 = ((v0 = v0), v1)))}<svelte:boundary>{@const v3 = t('e33', v2)}<span class:on={t('e34', true)}>{t('e35', fail(v1))}</span><u>{t('e36', ((v0 = v1), text(v3) + text(v1)))}</u><u>{t('e37', text(v1) + text(v1))}</u>{fail('F')}{#snippet failed(v3)}<i>{v3}</i>{/snippet}</svelte:boundary><svelte:boundary><span class:on={t('e38', v2)}>{t('e39', 'c&d')}</span></svelte:boundary>{/snippet}</svelte:boundary>{@html t('e40', '<s>h<\/s>')}
