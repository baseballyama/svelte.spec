<script>
	let obj = { n: 0 };
	$: console.log('obj', obj.n);
</script>

<button on:click={() => (obj.n += 1)}>x</button>
