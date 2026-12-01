<script>
	let show = $state(true);
	let count = $state(0);
</script>

{#if show}
	{(() => {
		$effect(() => {
			console.log('effect ' + count);
		});
		return '';
	})()}
{/if}
<button onclick={() => { count++; show = false; }}>both</button>
