<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{#if n}{@const A = b}{const b = 1}{A}{/if}
