<script>
	let count = 0;
	$: console.log('once');
	$: (() => console.log('fn', count))();
</script>

<button on:click={() => (count += 1)}>{count}</button>
