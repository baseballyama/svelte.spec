<script>
	let x = $state(1);
	let on = $state(false);
	const d = $derived.by(() => {
		if (x === 2) throw `error ${x}`;
		return x;
	});

	function read() {
		try {
			return d;
		} catch (e) {
			return e;
		}
	}

	read();

	$effect(() => {
		if (on) console.log('effect ' + read());
	});
</script>

<button
	onclick={() => {
		x = 2;
		on = true;
	}}>throw</button
>
<button onclick={() => (x = 0)}>recover</button>
<button onclick={() => (x = 5)}>change</button>
