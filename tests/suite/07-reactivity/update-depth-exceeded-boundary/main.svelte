<script>
	let count = $state(0);
	let go = $state(false);
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message.includes('effect_update_depth_exceeded'))}>
	{(() => {
		$effect(() => {
			if (go) count += 1;
		});
		return '';
	})()}
	<p>ok</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => (go = true)}>go</button>
