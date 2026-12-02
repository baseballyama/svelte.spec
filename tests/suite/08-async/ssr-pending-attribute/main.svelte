{#snippet pending()}
	<p>loading</p>
{/snippet}

<svelte:boundary {pending}>
	{@const data = await Promise.resolve('hello')}
	<p>{data}</p>
</svelte:boundary>
