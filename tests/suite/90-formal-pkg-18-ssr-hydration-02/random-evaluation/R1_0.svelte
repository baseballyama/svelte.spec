<svelte:options runes />

<script>
	import { t, text, fail } from './h.js';
	import C3 from './C3.svelte';

	let v0 = $state(text('b') + text(text('x<y') + text('x<y')));
	let v1 = $state('b');
</script>

<svelte:boundary>{#if t('e1', false)}<u>{t('e2', ((v0 = text(v0) + text(v1)), text(v0) + text(v1)))}</u>{:else if t('e3', true)}{@const v2 = t('e4', (v1 = (v0 = v1)))}<u>{t('e5', 'c&d')}</u><u>{t('e6', v1)}</u>{:else if t('e7', false)}{@const v2 = t('e8', ((v0 = 'c&d'), ((v0 = v0), v0)))}<i>{t('e9', v2)}</i><b title={t('e10', fail(v1))} {...t('e11', { title: 's', lang: 'en' })} data-x={t('e12', (v0 = v1))}>{t('e13', (v1 = v2))}</b>{:else}<u>{t('e14', 'x<y')}</u><b>{t('e15', ((v0 = ((v0 = v1), v0)), text(v0) + text(v0)))}</b>{/if}{#key t('e16', v0)}<span title={t('e17', text(v1) + text(v1))} {...t('e18', { title: 's', lang: 'en' })} class:on={t('e19', true)}>{t('e20', v1)}</span><u>{t('e21', v1)}</u><b class:on={t('e22', (v1 = (v0 = v0)))}>{t('e23', v0)}</b>{/key}<C3 a={t('e25', v1)} b={t('e26', v0)} /></svelte:boundary>{#snippet s4(v2, v3)}{#await t('e30', new Promise(() => {}))}<u>{t('e31', ((v0 = v2), v1))}</u><u>{t('e32', v3)}</u><u>{t('e33', text('a') + text('x<y'))}</u>{:then v4}<b>{t('e34', ((v1 = (v0 = v4)), 'x<y'))}</b><u>{t('e35', text(((v1 = v0), v4)) + text('b'))}</u><u>{t('e36', (v0 = v1))}</u>{/await}{/snippet}{@render s4(t('e28', ((v0 = text(v0) + text(v1)), (v0 = v0))), t('e29', v1))}
