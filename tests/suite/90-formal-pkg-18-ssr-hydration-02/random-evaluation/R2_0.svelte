<svelte:options runes />

<script>
	import { t, text, fail } from './h.js';
	import C6 from './C6.svelte';

	let v0 = $state('b');
</script>

{#snippet s5(v1, v2)}<u>{t('e3', v0)}</u><svelte:boundary>{@const v3 = t('e4', v2)}<u>{t('e5', v3)}</u>{#snippet failed(v3)}{@const v4 = t('e6', text('b') + text(((v0 = v2), v3)))}<b style:color={t('e7', 'blue')}>{t('e8', fail(v4))}</b><u>{t('e9', v4)}</u>{/snippet}</svelte:boundary>{/snippet}{@render s5(t('e1', 'a'), t('e2', v0))}<C6 a={t('e10', (v0 = v0))} {...t('e11', { b: 's' })} />
