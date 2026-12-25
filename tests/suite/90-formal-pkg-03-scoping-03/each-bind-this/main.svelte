<script>
	let xs = $state([{ a: 1 }]);
</script>

{#each xs as a}<div bind:this={a}></div>{/each}
