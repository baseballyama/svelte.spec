<script module>
	export { a };
</script>

<script>
	const x = 1;
</script>

{#snippet a()}{@render b()}{/snippet}
{#snippet b()}{@render c()}{/snippet}
{#snippet c()}{x}{/snippet}
