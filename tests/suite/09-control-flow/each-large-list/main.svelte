<script>
	let items = $state(Array.from({ length: 1000 }, (_, i) => i));
</script>

<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => (items = items.filter((n) => n % 2))}>odd</button>
<ul>{#each items as n (n)}<li>{n}</li>{/each}</ul>
<ol>{#each items as n}<li>{n}</li>{/each}</ol>
