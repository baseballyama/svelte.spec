<script>
	let { n, m, set } = $props();

	$effect.pre(() => {
		set(n);
	});

	$effect(() => {
		console.log(`m ${m}, document ${document.querySelector('p').textContent}`);
	});
</script>
