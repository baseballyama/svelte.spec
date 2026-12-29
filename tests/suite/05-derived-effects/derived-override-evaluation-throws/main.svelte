<script>
	let x = $state(0);
	let y = $state(0);
	let d = $derived.by(() => {
		if (x) throw 'error ' + x;
		return y;
	});

	function read() {
		try {
			return d;
		} catch (e) {
			return 'threw ' + e;
		}
	}

	$effect(() => {
		console.log('effect ' + read());
	});

	function assign() {
		x = 1;
		try {
			d = 5;
		} catch (e) {
			console.log('assignment threw ' + e);
		}
		console.log('read ' + read());
	}
</script>

<button onclick={assign}>assign</button>
<button onclick={() => (x = 0)}>recover</button>
