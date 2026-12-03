<script module>
	let n = $state(0);
	const d = $derived(n * 2);
	export { d as default };
</script>
