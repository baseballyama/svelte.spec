<script>
	const destroy = $effect.root(() => {
		$effect(() => () => {
			console.log('td1');
			throw new Error('boom');
		});
		$effect(() => () => {
			console.log('td2');
		});
	});
</script>

<button onclick={() => {
	try {
		destroy();
	} catch (e) {
		console.log('caught ' + e.message);
	}
}}>x</button>
