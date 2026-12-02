<script>
	let boxes = $state([]);
	let values = ['1', '2', '3'];
</script>

<button onclick={() => boxes.push('2')}>+</button>
{#each values as val}
	<input type="checkbox" value={val} bind:group={boxes} />
{/each}
<output>{JSON.stringify(boxes)}</output>
