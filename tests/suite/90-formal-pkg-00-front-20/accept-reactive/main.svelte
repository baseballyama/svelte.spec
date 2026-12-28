<script>
	let n = 1;
	$: console.log(n);
</script>

<button on:click={() => (n = 2)}>{n}</button>
