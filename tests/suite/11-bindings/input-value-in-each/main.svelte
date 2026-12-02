<script>
	let items = $state([{ v: 'a' }, { v: 'b' }]);
</script>

{#each items as item}
	<input bind:value={item.v} />
{/each}
<button onclick={() => items.push({ v: 'c' })}>add</button>
<button onclick={() => items.shift()}>shift</button>
<output>{items.map((i) => i.v).join(',')}</output>
