<svelte:options runes />

<script>
	function t(label, value = label) {
		console.log(label);
		return value;
	}
	let q = 1;
</script>

{#if true}{@debug c}{@debug q}{t('text')}{@const c = t('const')}{/if}
