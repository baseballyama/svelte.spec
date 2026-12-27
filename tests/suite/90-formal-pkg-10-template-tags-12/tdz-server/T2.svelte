<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{#if n}{const { a = b } = {}}{const b = 1}{/if}
