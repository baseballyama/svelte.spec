<script>
	let list = [{ n: 1 }];
	let numbers = [1];
</script>

{#each list as item}
	<button on:click={() => console.log((item.n = 5))}>{item.n}</button>
	<button on:click={() => console.log((item = { n: 6 }).n)}>{item.n}</button>
{/each}
{#each numbers as number}
	<button on:click={() => console.log((number = 7))}>{number}</button>
{/each}
