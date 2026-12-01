{#if true}
	<svelte:boundary>
		{@const a = b + 1}
		{@const b = 1}
		<p>{a}</p>
	</svelte:boundary>
{/if}
