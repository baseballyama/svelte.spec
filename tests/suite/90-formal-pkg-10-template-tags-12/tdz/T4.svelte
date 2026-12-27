<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{const D = $derived(n + b)}{#each [1] as x}{const c = D}{c}{/each}{const a = [D]}{let b = $state(n)}
