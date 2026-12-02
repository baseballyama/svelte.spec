<script>
	import Child from './Child.svelte';
</script>

<Child>
	{@const one = await 1}
	<p>{one}</p>
</Child>

{#snippet foo()}
	{@const x = await 'snippet'}
	<div>{x}</div>
{/snippet}

{@render foo()}

<svelte:boundary>
	{@const y = await 'boundary'}
	<div>{y}</div>
</svelte:boundary>
