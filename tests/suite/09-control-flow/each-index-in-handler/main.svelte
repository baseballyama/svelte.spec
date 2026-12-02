<script>
	let arr = $state([]);
	let counter = 0;
</script>

<button onclick={() => arr.push(String(counter++))}>add</button>
{#each arr as item, i}<button onclick={() => arr.splice(i, 1)}>{i}|{item}</button>{/each}
