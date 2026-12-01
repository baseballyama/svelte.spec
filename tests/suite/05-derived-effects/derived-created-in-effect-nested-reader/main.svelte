<script>
	let s = $state(1);
	$effect(() => {
		const l = $derived(s * 2);
		console.log('outer ' + l);
		$effect(() => {
			console.log('inner ' + l);
		});
	});
</script>

<button onclick={() => s++}>inc</button>
