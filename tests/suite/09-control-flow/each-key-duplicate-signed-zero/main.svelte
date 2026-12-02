<script>
	let items = $state([{ k: NaN }, { k: 0 }]);
</script>

<button onclick={() => items.push({ k: NaN })}>nan</button>
<button onclick={() => items.push({ k: -0 })}>zero</button>
{#each items as item (item.k)}<span>{item.k}</span>{/each}
