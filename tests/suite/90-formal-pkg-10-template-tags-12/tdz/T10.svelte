<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{#if n === 1}{const b = n}{const a = b}{a}{/if}{const b = 1}
