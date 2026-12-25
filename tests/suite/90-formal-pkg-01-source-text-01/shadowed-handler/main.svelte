<script>
	let x = 0, y;
	$: y = x;
</script>

<button on:click={($effect) => {
	$effect.preventDefault();
}}>a</button>
