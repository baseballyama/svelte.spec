<script module>
	let a = 0;
</script>

<script>
	let x;
	$: x = a;
</script>

<button on:click={() => (a = 1)}>{x}</button>
