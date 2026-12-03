<script>
	let show = $state(true);
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	{#if show}
		{(() => {
			$effect(() => () => {
				console.log('td1');
				throw new Error('teardown failed');
			});
			$effect(() => () => {
				console.log('td2');
			});
			return '';
		})()}
	{/if}
	<p>content</p>
</svelte:boundary>
<button onclick={() => (show = false)}>hide</button>
