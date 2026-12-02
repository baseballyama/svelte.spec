<script>
	let n = $state(1);
	let parity = $derived(n % 2);

	$inspect(parity).with((type, value) => console.log(type, value));
</script>

<button onclick={() => (n += 2)}>{n}</button>
