<script>
	let x = $state(1);
	let y = 2;
	export { x, y as z };
</script>

<button onclick={() => x++}>{x}</button>
