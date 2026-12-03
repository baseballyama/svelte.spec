<script>
	let s = $state(1);
	let show = $state(true);
</script>

<button onclick={() => s++}>inc</button>
<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	{#snippet s()}a{/snippet}
	<span>{@render s()} {typeof s}</span>
{/if}
<p>{s}</p>
