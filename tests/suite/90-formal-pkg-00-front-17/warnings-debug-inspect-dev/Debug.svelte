<script>
	let { fails } = $props();
	const f = () => {};
	const x = $derived.by(() => {
		if (fails) throw new Error('x');
		return 1;
	});
	const g = () => {};
</script>

{@debug f, x, g}
