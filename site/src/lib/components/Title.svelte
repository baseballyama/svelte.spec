<script>
	/** Renders a clause title; `code` spans become <code>. */
	/** @type {{ text: string }} */
	let { text } = $props();

	const parts = $derived(text.split(/(`[^`]+`)/g).filter(Boolean));
</script>

{#each parts as part, i (i)}{#if part.startsWith('`') && part.endsWith('`') && part.length > 1}<code>
			{part.slice(1, -1)}
		</code>{:else}{part}{/if}{/each}
