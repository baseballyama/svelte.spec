<script module>
	let { a, b: [c = 1, ...r] } = $effect.pre(() => {});
</script>
