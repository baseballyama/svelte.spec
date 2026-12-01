<script>
	let count = $state(0);
	let other = $state(0);
	let d = $derived.by(() => {
		console.log('evaluate ' + count);
		return count;
	});
</script>

<button onclick={() => console.log('read ' + d + ' ' + d)}>read</button>
<button onclick={() => other++}>other</button>
<button onclick={() => count++}>inc</button>
