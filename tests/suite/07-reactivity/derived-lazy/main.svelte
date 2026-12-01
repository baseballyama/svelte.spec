<script>
	let count = $state(0);
	let d = $derived.by(() => {
		console.log('evaluate ' + count);
		return count;
	});
</script>

<button onclick={() => count++}>inc</button>
<button onclick={() => console.log('read ' + d)}>read</button>
