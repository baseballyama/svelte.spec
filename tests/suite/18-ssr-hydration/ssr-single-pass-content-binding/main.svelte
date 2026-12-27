<svelte:options runes />

<script>
	function t(label, value = label) {
		console.log(label);
		return value;
	}
	const set = () => {};
</script>

<textarea bind:value={() => t('v'), set} title={t('a')} {...t('s', {})} lang={t('b')}></textarea>
<div contenteditable="true" bind:innerHTML={() => t('h'), set} title={t('c')}></div>
