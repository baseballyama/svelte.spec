<script>
	let obj = { n: 1 };
	$: console.log('obj', obj.n);
</script>

<button on:click={() => (obj = obj)}>same</button>
