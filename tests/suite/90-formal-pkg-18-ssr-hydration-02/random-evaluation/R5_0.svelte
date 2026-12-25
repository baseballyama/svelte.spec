<svelte:options runes />

<script>
	import { t, text, fail } from './h.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';

	let v0 = $state(text('c&d') + text('b'));
</script>

{#each t('e1', ['p', 'q']) as v1}<svelte:boundary><u>{t('e2', (v0 = fail(v1)))}</u><i title={t('e3', v1)} data-x={t('e4', v1)}>{t('e5', (v0 = ((v0 = v1), v0)))}</i><u>{t('e6', ((v0 = text(v1) + text(v0)), text(v1) + text(v0)))}</u></svelte:boundary><C13 a={t('e8', 'b')} b={t('e10', 'a')} />{#each t('e15', ['p']) as v2}<b style:color={t('e16', 'red')}>{t('e17', fail(v0))}</b><u>{t('e18', (v0 = v1))}</u><u>{t('e19', v2)}</u>{:else}<u>{t('e20', 'a')}</u>{/each}{:else}<C14 {...t('e21', { a: 's' })} /><svelte:element this={t('e25', 'section')}>{t('e26', (v0 = v0))}</svelte:element><svelte:element this={t('e27', 'section')} data-x={t('e28', (v0 = 'b'))}>{t('e29', text(text(v0) + text(v0)) + text((v0 = v0)))}</svelte:element>{/each}<i title={t('e30', v0)} data-x={t('e31', 'c&d')}>{t('e32', ((v0 = (v0 = v0)), ((v0 = v0), v0)))}</i>
