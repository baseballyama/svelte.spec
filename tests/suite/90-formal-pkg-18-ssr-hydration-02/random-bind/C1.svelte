<svelte:options runes />

<script>
	import { t, text } from './h.js';
	import C2 from './C2.svelte';

	let { a: v0, b: v1 = $bindable() } = $props();
	let v2 = $state(undefined);
</script>

{#if t('e2', true)}<span title={t('e3', v2)} class:on={t('e4', v2)} style:color={t('e5', 'red')}>{t('e6', text(text(v0) + text(v0)) + text(text(v0) + text(v0)))}</span>{:else if t('e7', 'b')}{@const v3 = t('e8', text('a') + text('b'))}<u>{t('e9', v1)}</u>{:else}<u>{t('e10', v2)}</u><u>{t('e11', text(v1) + text(v2))}</u><span data-x={t('e12', v1)} style:color={t('e13', 'red')}>{t('e14', text(v0) + text(v1))}</span>{/if}<C2 bind:a={v2} bind:b={v1} /><i title={t('e19', text(v0) + text(text(v0) + text(v0)))} {...t('e20', { title: 's', lang: 'en' })} class:on={t('e21', true)}>{t('e22', text(v0) + text('b'))}</i>
