<script module>
	export { a };
</script>

<script>
	const x = 1;
</script>

{#snippet a()}{@render b()}{/snippet}
{#snippet b()}{#if false}{@render a()}{/if}{x}{/snippet}
