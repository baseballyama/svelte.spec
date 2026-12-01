<script>
	let n = $state(0);
	let d = $derived.by(() => n + d);
	function read() {
		try {
			d;
			console.log('no error');
		} catch {
			console.log('threw');
		}
	}
</script>

<button onclick={read}>read</button>
