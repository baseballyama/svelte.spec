<svelte:options runes />

<script>
	import { getAbortSignal } from 'svelte';
	import { t, log, text } from './h.js';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';

	const signal = getAbortSignal();
	signal.addEventListener('abort', () => log('abort'));
	let v0 = $state('c&d');
</script>

<C6 a={t('e2', (v0 = text(v0) + text(v0)))} b={t('e3', ((v0 = text(v0) + text(v0)), ((v0 = v0), v0)))} />{#if t('e15', false)}{#key t('e16', 'c&d')}<u>{t('e17', v0)}</u><u>{t('e18', (v0 = ((v0 = v0), v0)))}</u><i title={t('e19', text('c&d') + text((v0 = v0)))} style:color={t('e20', 'red')}>{t('e21', 'c&d')}</i>{/key}<u>{t('e22', text('x<y') + text(((v0 = v0), v0)))}</u><C8 a={t('e24', v0)} b={t('e25', v0)} />{:else if t('e31', false)}<u>{t('e32', text('c&d') + text(text(v0) + text(v0)))}</u><C9 a={t('e33', text(text(v0) + text(v0)) + text(v0))} b={t('e34', (v0 = text(v0) + text(v0)))} />{:else if t('e36', true)}{#await t('e37', new Promise(() => {}))}{@const v1 = t('e38', text(v0) + text(v0))}<u>{t('e39', text(v1) + text((v0 = v1)))}</u><b data-x={t('e40', 'x<y')}>{t('e41', text(((v0 = v0), v0)) + text((v0 = v0)))}</b>{:then v1}{@const v2 = t('e42', (v0 = ((v0 = v1), v1)))}<span title={t('e43', v2)} {...t('e44', { title: 's', lang: 'en' })}>{t('e45', (v0 = 'x<y'))}</span><span data-x={t('e46', v1)}>{t('e47', text(v0) + text(((v0 = v1), v0)))}</span>{/await}{#key t('e48', text(((v0 = v0), v0)) + text((v0 = v0)))}<b>{t('e49', text(v0) + text(text(v0) + text(v0)))}</b>{/key}{/if}<C10 a={t('e50', text(v0) + text(v0))} />
