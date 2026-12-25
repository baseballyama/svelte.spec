<script>
	let xs = $state([{ a: 1 }]);
</script>

{#each xs as { value }}<input bind:value />{/each}
