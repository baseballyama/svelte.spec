<script>
	let a = 1;
</script>

{#each [1] as x}{x}{#snippet a()}1{/snippet}{/each}<p>{#snippet a()}1{/snippet}</p>{#snippet b(a)}{a}{/snippet}
