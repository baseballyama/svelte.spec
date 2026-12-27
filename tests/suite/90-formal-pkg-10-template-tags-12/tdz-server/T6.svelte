<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{const D = $derived(b), E = $derived.by(() => D)}{#if n}x{/if}{const F = $derived([n, E])}{const a = F}{const b = 1}
