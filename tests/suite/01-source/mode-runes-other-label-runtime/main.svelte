<script>
	let count = $state(0);
	let positive = $derived(count > 0);

	label: {
		console.log(`label ${positive}`);
	}
</script>

<button onclick={() => count++}>inc</button>
<output>{positive}</output>
