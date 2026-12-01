<script>
	let a = 1;
	let b = 2;
	$: console.log(`${a} + ${b} = ${sum}`);
	$: sum = a + b;
</script>

<button on:click={() => (a += 1)}>a</button>
