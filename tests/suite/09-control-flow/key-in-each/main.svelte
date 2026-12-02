<script>
	let items = $state([{ id: 1, v: 0 }, { id: 2, v: 0 }]);
</script>

<button onclick={() => items[0].v++}>first</button>
<button onclick={() => items.reverse()}>reverse</button>
<p>{#each items as item (item.id)}{#key item.v}<span>{item.id}:{item.v}</span>{/key}{/each}</p>
