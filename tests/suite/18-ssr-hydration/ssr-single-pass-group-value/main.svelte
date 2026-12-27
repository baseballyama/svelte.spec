<svelte:options runes />

<script>
	let one = $state('a');
	let many = $state(['b']);
	function t(label, value) {
		console.log(label);
		return value;
	}
</script>

<input type="radio" bind:group={one} value={t('radio', 'a')} />
<input type="checkbox" bind:group={many} value={t('checkbox', 'b')} />
