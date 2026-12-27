<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{const a = n + D}{const D = $derived(n + b)}{const b = 1}
