<script>
	let xs = $state([{ a: 1 }]);
</script>

{#each xs as a}<input bind:value={a} />{/each}
