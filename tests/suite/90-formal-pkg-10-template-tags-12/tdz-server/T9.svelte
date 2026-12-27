<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

{const a = n === 2 && b}{const D = $derived(b)}{const b = 'ok'}{a}{D}
