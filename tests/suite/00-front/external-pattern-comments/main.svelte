<script>
	let items = $state([{ a: 1 }]);
</script>

{#each items as { a /* } */ }}{a}{/each}
