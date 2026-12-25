<svelte:options runes />

<script>
	import { t, text } from './h.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';

	let v0 = $state('x<y');
	let v1 = $state('x<y');
</script>

<C3 bind:a={v0} />{#each t('e23', ['p']) as v2}<svelte:element this={t('e24', undefined)} title={t('e25', v0)} {...t('e26', { title: 's', lang: 'en' })} class:on={t('e27', false)}>{t('e28', v1)}</svelte:element>{#await t('e29', new Promise(() => {}))}{@const v3 = t('e30', v1)}<u>{t('e31', v2)}</u><u>{t('e32', v0)}</u><span title={t('e33', v1)} style:color={t('e34', 'red')}>{t('e35', 'x<y')}</span>{:then v3}{@const v4 = t('e36', 'x<y')}<u>{t('e37', text(v1) + text('x<y'))}</u><u>{t('e38', 'x<y')}</u>{/await}{@html t('e39', '<s>h<\/s>')}{/each}<C4 bind:a={v1} />
