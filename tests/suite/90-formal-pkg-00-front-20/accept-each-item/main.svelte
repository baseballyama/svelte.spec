<script>
	let xs = [1];
</script>

{#each xs as x}<button onclick={() => (x = 2)}>{x}</button>{/each}
