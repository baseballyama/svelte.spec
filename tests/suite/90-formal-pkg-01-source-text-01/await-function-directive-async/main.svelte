<script>
	let x = 0, y;
	$: y = x;
</script>

<button on:click={async () => {
	await x;
}}>a</button>
