<script>
	let pair = { x: 1, y: [2] };
	$: ({ x, y: [z] } = pair);
</script>

<button on:click={() => (pair = { x: 10, y: [20] })}>set</button>
<p>{x} {z}</p>
