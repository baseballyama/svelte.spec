<script>
	let n = $state(1);
	let d = $derived(n * 2);
	d = undefined;
</script>

<p>{String(d)}</p>
