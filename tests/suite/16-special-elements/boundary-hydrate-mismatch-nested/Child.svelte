<svelte:boundary onerror={() => console.log('outer onerror')}>
	<div>
		<svelte:boundary onerror={() => console.log('inner onerror')}>
			<p>inner</p>
			{#snippet failed()}
				<p>inner failed</p>
			{/snippet}
		</svelte:boundary>
	</div>

	{#snippet failed()}
		<p>outer failed</p>
	{/snippet}
</svelte:boundary>
