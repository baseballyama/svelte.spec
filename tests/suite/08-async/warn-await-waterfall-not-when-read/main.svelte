<script>
	let n = $state(1);

	let c = $derived(await Promise.resolve(n * 10));
</script>

<button onclick={() => n++}>more</button>
<p>{c}</p>
