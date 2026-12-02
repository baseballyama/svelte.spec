<script>
	let numbers = $state([{ id: 1 }, { id: 2 }, { id: 3 }]);
</script>

<button onclick={() => numbers.push({ id: numbers.length + 1 })}>push</button>
<button onclick={() => numbers.pop()}>pop</button>
<button onclick={() => numbers.splice(1, 1)}>splice</button>
<button onclick={() => (numbers.length = 0)}>truncate</button>
<p>{#each numbers as number}<span>{number.id}</span>{:else}empty{/each}</p>
