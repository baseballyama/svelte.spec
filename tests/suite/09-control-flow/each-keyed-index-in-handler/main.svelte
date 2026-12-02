<script>
	let items = $state(['a', 'b', 'c']);
</script>

<button onclick={() => items.reverse()}>reverse</button>
<p>{#each items as item, i (item)}<button onclick={() => console.log(item + i)}>{item}</button>{/each}</p>
