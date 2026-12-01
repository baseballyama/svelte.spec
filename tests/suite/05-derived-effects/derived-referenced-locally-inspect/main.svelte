<script>
	let n = $state(0);
	let d = $derived(n * 2);
	$inspect(d);
	$inspect(d).with(() => {});
</script>

<button onclick={() => n++}>{d}</button>
