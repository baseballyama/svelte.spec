<script>
	let { expose } = $props();

	const value = $derived.by(() => {
		$effect(() => {
			console.log('run');
			return () => console.log('teardown');
		});
		return 1;
	});

	$effect(() => expose(() => value));

	function fade() {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<p out:fade|global>child</p>
