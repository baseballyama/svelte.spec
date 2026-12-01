<svelte:boundary onerror={() => {}}>
	<p>a</p>
	{#snippet failed()}<b>failed</b>{/snippet}
</svelte:boundary>
