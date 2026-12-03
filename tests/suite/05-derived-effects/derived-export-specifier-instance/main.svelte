<script>
	let n = $state(0);
	const d = $derived(n * 2);
	export { d };
</script>

<button onclick={() => n++}>inc</button>
