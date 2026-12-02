<script>
	function fade(node) {
		return { duration: 400, tick: (t) => node.setAttribute('t', String(t)) };
	}

	let shown = $state(true);
	let id = 1;
	let items = $state([]);
</script>

<button onclick={() => items.push({ id: id++ })}>add</button>
<button onclick={() => (shown = !shown)}>toggle</button>
<button onclick={() => (items = items.filter((i) => i.id !== 1))}>remove 1</button>

{#if shown}
	<section transition:fade>
		{#each items as thing (thing.id)}
			<div in:fade|local out:fade|local>Thing {thing.id}</div>
		{/each}
	</section>
{/if}
