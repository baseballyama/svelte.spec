<script>
	let n = 1;
	$: double = n * 2;
	export { double };
</script>

<button on:click={() => n++}>{double}</button>
