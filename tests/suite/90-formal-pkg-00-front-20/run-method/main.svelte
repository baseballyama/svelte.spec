<script>
	let list = [1, 2];
</script>

<button on:click={() => list.push(3)}>a</button>
<button on:click={() => (list = list)}>b</button>
<button on:click={() => { list.pop(); list.fill(4); list = list; }}>c</button>
{#each list as x}<p>{x}</p>{/each}
