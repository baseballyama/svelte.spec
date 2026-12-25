<script>
	let b = $state(10);

	function plus_b(n) {
		return n + b;
	}

	const d = $derived(plus_b(await Promise.resolve(1)));
</script>

<button onclick={() => b++}>b</button>
<p>{d}</p>
<p>{plus_b(await Promise.resolve(2))}</p>
