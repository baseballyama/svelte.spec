<svelte:options runes />

<script>
	import { t, text } from './h.js';
	import C5 from './C5.svelte';

	let v0 = $state('a');
	let v1 = $state(undefined);
</script>

<svelte:element this={t('e1', 'section')} title={t('e2', text(v0) + text(v0))}>{t('e3', v1)}</svelte:element>{#key t('e4', text(v0) + text(text(v0) + text(v1)))}<u>{t('e5', v0)}</u>{#key t('e6', v0)}<u>{t('e7', text(v1) + text(text(v0) + text(v1)))}</u><u>{t('e8', v1)}</u><i style:color={t('e9', 'red')}>{t('e10', text(v0) + text(text(v0) + text(v1)))}</i>{/key}<C5 a={t('e11', 'a')} bind:b={v0} />{/key}
