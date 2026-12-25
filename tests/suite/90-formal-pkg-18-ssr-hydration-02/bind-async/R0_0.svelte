<svelte:options runes />

<script>
	import { t } from './h.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	t('script', undefined);
	let v0 = $state(undefined);
	let v1 = $state(undefined);
	let v2 = $state('given');
</script>

<p title={v0}>{t('before', v0)}</p>{#if v1}{'second is set'}{:else}{'second is not set'}{/if}<C1 bind:value={v0} /><C2 bind:value={v1} />{t('after', v1)}
