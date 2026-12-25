<script>
	let x = 0, y;
	$: y = x;
</script>

<button onclick={() => $effect.tracking()}>a</button>
