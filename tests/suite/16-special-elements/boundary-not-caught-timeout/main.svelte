<script>
	let done = $state(false);
	$effect(() => {
		setTimeout(() => {
			done = true;
			try {
				throw new Error('late');
			} catch (e) {
				console.log('caught by user code');
			}
		});
	});
</script>

<svelte:boundary onerror={() => console.log('onerror')}>
	<p>{done}</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
