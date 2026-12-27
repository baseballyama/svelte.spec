<script>
	let items = $state([1, 2]);
	const move = () => ({ duration: 0 });
	const out = () => ({ duration: 100 });
</script>

<button onclick={() => (items = [2])}>remove</button>
<button onclick={() => (items = [1, 2])}>restore</button>

{#each items as item (item)}
	<p id="i{item}" animate:move out:out>{item}</p>
{/each}
