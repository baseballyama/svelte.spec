<script>
	let items = $state([
		{ id: 1, html: '<div>1</div>', color: 'red' },
		{ id: 2, html: '<div>2</div>' },
		{ id: 3, html: '<div>3</div>' }
	]);
</script>

{#snippet row(item)}<li>{item.id}</li>{#if item.color}<span>{item.color}</span>{/if}{/snippet}

<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => items.splice(2, 0, items.splice(0, 1)[0])}>move first to end</button>
<button onclick={() => items.forEach((item) => (item.html = item.html.replace(/div/g, 'em')))}>retag</button>
<section>{#each items as item (item.id)}{@html item.html}{/each}</section>
<ul>{#each items as item (item.id)}{@render row(item)}{/each}</ul>
