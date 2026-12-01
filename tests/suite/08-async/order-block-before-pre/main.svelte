<script>
	let count = $state(0);

	$effect.pre(() => {
		console.log(`pre ${count}`);
	});

	function log(message) {
		console.log(message);
		return '';
	}
</script>

<button onclick={() => count++}>increment</button>

{#if count % 2 === 0}
	{log(`even ${count}`)}
{:else}
	{log(`odd ${count}`)}
{/if}
