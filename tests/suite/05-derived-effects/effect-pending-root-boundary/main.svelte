<script>
	let n = $state(1);
	const get = () => $effect.pending();
	let d = $derived($effect.pending() + n);
</script>

<p>{$effect.pending()} {get()} {d}</p>
