<script>
	let n = $state(0);
	let parity = $derived(await Promise.resolve(n % 2));

	$effect(() => {
		console.log(`parity ${parity}`);
	});
</script>

<button onclick={() => (n += 2)}>add two</button>
<button onclick={() => (n += 1)}>add one</button>
<p>{n} {parity}</p>
