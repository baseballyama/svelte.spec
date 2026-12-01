<script>
	let a = 0;
	let b = 0;
	$: console.log('sum', a + b);
</script>

<button on:click={() => { a += 1; b += 1; a += 1; }}>inc</button>
