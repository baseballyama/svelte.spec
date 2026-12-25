<svelte:options runes />

<script>
	function t(label, value = label) {
		console.log(label);
		return value;
	}
</script>

<i>{t('before')}</i><textarea title={t('a')} value={t('v')} lang={t('b')}></textarea><i>{t('after')}</i>
