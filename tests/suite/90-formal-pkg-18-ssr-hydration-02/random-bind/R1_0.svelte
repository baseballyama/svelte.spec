<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let v0 = $state('x<y');
	let v1 = $state(undefined);
</script>

<span title={t('e1', 'x<y')} {...t('e2', { title: 's', lang: 'en' })}>{t('e3', 'x<y')}</span>{#await t('e4', new Promise(() => {}))}{#each t('e5', []) as v2}<u>{t('e6', 'c&d')}</u>{:else}<u>{t('e7', v1)}</u>{/each}{#await t('e8', new Promise(() => {}))}<span title={t('e9', v1)}>{t('e10', v1)}</span><span style:color={t('e11', 'red')}>{t('e12', text('b') + text('b'))}</span><u>{t('e13', v0)}</u>{:then v2}{@const v3 = t('e14', text(v0) + text('a'))}<span title={t('e15', text('c&d') + text(text(v1) + text(v0)))}>{t('e16', v3)}</span><b>{t('e17', v3)}</b>{/await}{:then v2}{#if t('e18', false)}<u>{t('e19', 'x<y')}</u><i title={t('e20', text(v1) + text(v0))}>{t('e21', 'x<y')}</i>{:else if t('e22', false)}{@const v3 = t('e23', v2)}<b>{t('e24', text(v0) + text('a'))}</b><i>{t('e25', text(v1) + text(v3))}</i>{/if}{/await}{#each t('e26', ['p', 'q']) as v2}{@const v3 = t('e27', v0)}{#each t('e28', ['p', 'q']) as v4}<i class:on={t('e29', true)}>{t('e30', v4)}</i>{/each}{/each}
