<script>
	let count = $state(0);
	const a = $derived(count > 0 ? b + 1 : 0);
	const b = $derived(a * 2);
</script>

<button onclick={() => count++}>inc</button>
<p>{b}</p>
