<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{#if n}{const D = $derived(b)}{@const A = D}{let b = $state(1)}{A}{/if}
