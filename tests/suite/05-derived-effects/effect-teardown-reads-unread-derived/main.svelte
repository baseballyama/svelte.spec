<script>
	let count = $state(1);
	let squared = $derived(count * count);

	$effect(() => {
		console.log('count: ' + count);
		return () => {
			console.log('squared: ' + squared);
		};
	});
</script>

<button onclick={() => count++}>increment</button>

{#if count % 2 === 0}
	<p>squared: {squared}</p>
{/if}
