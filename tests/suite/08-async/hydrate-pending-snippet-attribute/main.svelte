{#snippet pending()}
	<p>loading</p>
{/snippet}

<svelte:boundary {pending}>
	{@const data = await Promise.resolve('data')}
	<p>{data}</p>
</svelte:boundary>
