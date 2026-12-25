<svelte:options runes />

<script>
	import { t, text } from './h.js';
	import C1 from './C1.svelte';

	let v0 = $state(undefined);
	let v1 = $state(undefined);
</script>

<C1 {...t('e1', { a: 's' })} bind:b={v0} />{#key t('e23', text(text(v1) + text(v1)) + text(v0))}{#key t('e24', v0)}<i data-x={t('e25', v0)} class:on={t('e26', true)}>{t('e27', text(v1) + text(v0))}</i><i style:color={t('e28', 'red')}>{t('e29', 'x<y')}</i>{/key}{/key}
