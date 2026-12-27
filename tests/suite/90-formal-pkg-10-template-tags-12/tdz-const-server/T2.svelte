<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{#if n}{const b = n}{@const A = b + 1}{const c = A + b}{c}{/if}
