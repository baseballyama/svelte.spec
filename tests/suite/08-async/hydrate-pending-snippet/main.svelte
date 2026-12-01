<h1>before</h1>

<svelte:boundary>
	<p>{await Promise.resolve('content')}</p>

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>

<p>{await Promise.resolve('outside')}</p>
