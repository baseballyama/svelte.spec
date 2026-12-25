<svelte:options runes />

<script>
	import { t, text } from './h.js';

	let v0 = $state(undefined);
	let v1 = $state(text('c&d') + text(v0));
	let v2 = $state(undefined);
</script>

<i>{t('e1', 'c&d')}</i>{#if t('e2', 'b')}<u>{t('e3', v1)}</u>{:else if t('e4', false)}{#await t('e5', 'w')}<u>{t('e6', v1)}</u><u>{t('e7', 'x<y')}</u>{:then v3}<span title={t('e8', v3)} {...t('e9', { title: 's', lang: 'en' })}>{t('e10', 'x<y')}</span><u>{t('e11', v0)}</u><u>{t('e12', 'b')}</u>{/await}{@html t('e13', '<s>h<\/s>')}{/if}
