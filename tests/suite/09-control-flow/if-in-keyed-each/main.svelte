<script>
	let items = $state([{ id: 1, on: true }, { id: 2, on: false }, { id: 3, on: true }]);
</script>

<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => (items[1].on = !items[1].on)}>toggle middle</button>
<output>{#each items as item (item.id)}<p>{item.id}</p>{#if item.on}<b>({item.id})</b>{:else}<i>-</i>{/if}{/each}</output>
