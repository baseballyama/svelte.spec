{#if true}
	{@const alias = test}
	{#snippet test()}<b>t</b>{/snippet}
	<p>{@render alias()}</p>
{/if}
