<script>
	let n = $state(0);
	let d = $derived.by(() => {
		if (n === 1) throw new Error('boom');
		return n;
	});
	function read() {
		try {
			console.log('value', d);
		} catch (e) {
			console.log('caught', e.message);
		}
	}
</script>

<button onclick={read}>read</button>
<button onclick={() => n++}>inc</button>
