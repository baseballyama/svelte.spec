<script>
	let count = $state(0);
	let d = $derived.by(() => {
		console.log('evaluate ' + count);
		if (count === 1) throw new Error('odd ' + count);
		return count;
	});
	function read() {
		try {
			console.log('value ' + d);
		} catch (e) {
			console.log('caught ' + e.message);
		}
	}
</script>

<button onclick={read}>read</button>
<button onclick={() => count++}>inc</button>
