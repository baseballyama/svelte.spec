<svelte:options runes />

<script>
	function t(label, value = label) {
		console.log(label);
		return value;
	}
</script>

<i>{t('before')}</i><svelte:element this={t('tag', 'b')}>{t('content')}</svelte:element>
