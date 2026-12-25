<script module>
	export { a };
</script>

{#snippet a()}{#each [1] as i}{@const j = i}{i}{j}{/each}{#snippet c()}text{/snippet}{@render c()}{/snippet}
