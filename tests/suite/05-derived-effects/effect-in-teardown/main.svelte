<script>
	let n = $state(0);
	$effect(() => {
		n;
		return () => {
			try {
				$effect(() => {});
			} catch (e) {
				console.log(e.message.includes('effect_in_teardown'));
			}
		};
	});
</script>

<button onclick={() => n++}>inc</button>
