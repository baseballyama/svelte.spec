<svelte:boundary onerror={() => {}}>
	<p>a</p>
	{#snippet other()}<i>other</i>{/snippet}
	{@render other()}
	{#snippet failed()}<b>failed</b>{/snippet}
	{#snippet pending()}<b>pending</b>{/snippet}
</svelte:boundary>
<svelte:boundary failed={undefined} />
