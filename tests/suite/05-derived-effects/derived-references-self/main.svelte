<script>
	let n = $state(0);
	let d = $derived.by(() => n + d);
</script>

<p>{d}</p>
