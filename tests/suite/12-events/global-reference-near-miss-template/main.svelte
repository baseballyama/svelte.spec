<script module>
	function onkeydown() {}
</script>

<button {onkeydown}>module</button>

{#each [() => {}] as onclick}
	<button {onclick}>each</button>
{/each}

{#each [1] as item, onfocus}
	<button onfocus={onfocus}>{item}</button>
{/each}

{#snippet s(onclick)}
	<button {onclick}>snippet</button>
{/snippet}

{@render s(() => {})}

{#if true}
	{@const onclick = () => {}}
	<button {onclick}>const</button>
{/if}
