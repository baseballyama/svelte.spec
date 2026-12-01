<script>
	let a = $state(1);
	let b = $state(10);

	let total = $derived((await Promise.resolve(a)) + b);
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>

<p>{total}</p>
