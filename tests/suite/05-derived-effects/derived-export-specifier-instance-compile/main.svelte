<script>
	let n = $state(0);
	const d = $derived(n * 2);
	let e = $derived.by(() => n + 1);
	export { d, e as plusOne };
</script>
