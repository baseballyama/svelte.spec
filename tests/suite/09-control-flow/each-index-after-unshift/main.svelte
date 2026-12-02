<script>
	const items = $state([{ t: 0 }]);
</script>

<button onclick={() => items.unshift({ t: items.length })}>add</button>
<button onclick={() => (items.at(-1).t = 10)}>adjust</button>
<p>{#each items as item, index (item)}<span>{item.t}@{index}</span>{/each}</p>
<p>{#each items as item, index}<span>{item.t}@{index}</span>{/each}</p>
