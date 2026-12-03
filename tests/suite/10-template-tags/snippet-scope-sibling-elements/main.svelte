<script>
	let numbers = $state([1, 2]);
</script>

<button onclick={() => numbers.push(numbers.length + 1)}>push</button>
<div>
	{#snippet x(n)}<p>a{n}</p>{/snippet}
	{#each numbers as n}{@render x(n)}{/each}
</div>
<div>
	{#snippet x(n)}<p>b{n}</p>{/snippet}
	{#each numbers as n}{@render x(n)}{/each}
</div>
