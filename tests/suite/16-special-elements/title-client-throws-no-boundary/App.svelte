<script>
	function title() {
		throw new Error('oops');
	}
</script>

<svelte:head>
	<title>page {title()}!</title>
</svelte:head>
