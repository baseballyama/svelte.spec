<script>
	let n = $state(0);
	let d = $derived.by(() => {
		n;
		return $effect.tracking();
	});
</script>

<button onclick={() => console.log(d)}>read</button>
