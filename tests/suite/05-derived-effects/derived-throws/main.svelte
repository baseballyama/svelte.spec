<script>
	let n = $state(0);
	let d = $derived.by(() => {
		console.log('compute');
		if (n === 1) throw new Error('boom');
		return n;
	});
	function read() {
		try {
			console.log(d);
		} catch (e) {
			console.log(e.message);
		}
	}
</script>

<button onclick={read}>read</button>
<button onclick={() => n++}>inc</button>
