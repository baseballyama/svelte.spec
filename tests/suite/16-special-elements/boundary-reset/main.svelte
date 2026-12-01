<script>
	import Child from './Child.svelte';
	let broken = $state(false);
</script>

<svelte:boundary>
	<Child {broken} />
	{#snippet failed(error, reset)}
		<button
			onclick={() => {
				broken = false;
				reset();
			}}>reset</button
		>
	{/snippet}
</svelte:boundary>
<button onclick={() => (broken = true)}>break</button>
