<script>
	let x = 0, y;
	$: y = x;
</script>

<button on:click={async () => {
	for await (const i of [1]) x += i;
}}>a</button>
