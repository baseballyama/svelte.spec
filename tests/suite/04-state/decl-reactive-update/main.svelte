<script>
	let count = $state(0);
	let other = $state(0);

	$effect(() => {
		console.log(`count ${count}`);
	});
</script>

<button onclick={() => (count = count + 1)}>{count}</button>
<button onclick={() => (other = other + 1)}>{other}</button>
