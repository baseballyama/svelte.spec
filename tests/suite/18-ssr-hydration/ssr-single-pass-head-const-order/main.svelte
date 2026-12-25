<svelte:options runes />

<script>
	function t(label, value = label) {
		console.log(label);
		return value;
	}
</script>

<p>{t('first')}</p>
{#if true}<u>{t('text')}</u>{@const c = t('const')}{c}{/if}
<svelte:head><title>{t('title')}</title><meta name="a" content={t('meta')} /></svelte:head>
