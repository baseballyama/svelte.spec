<script>
	let count = $state(0);
	const d = $derived.by(() => {
		console.log('evaluate ' + count);
		if (count === 0) throw new Error('zero');
		return count;
	});
	function read() {
		try {
			console.log('value ' + d);
		} catch (e) {
			console.log('caught ' + e.message);
		}
	}
	read();
</script>

<button onclick={read}>read</button>
<button onclick={() => count++}>inc</button>
