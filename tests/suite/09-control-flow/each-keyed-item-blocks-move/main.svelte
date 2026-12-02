<script>
	let array = $state([1, 2, 3]);
</script>

<button onclick={() => array.reverse()}>reverse</button>
<div>{#each array as item (item)}<p>{item}</p>{#if true}<p>({item})</p>{/if}{#each [item] as x}<i>{x}</i>{/each}{/each}</div>
