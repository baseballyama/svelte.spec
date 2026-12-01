<script>
	let x = 0;
	let y = 0;
	$: z = y;
	$: setY(x);
	function setY(value) {
		y = value;
	}
</script>

<button on:click={() => (x += 1)}>inc</button>
<p>{x} {y} {z}</p>
