<script module>
	export { a };
</script>

<script>
	const x = 1;
</script>

{#snippet a(n)}{n}{#if n}{@render b(n - 1)}{/if}{/snippet}
{#snippet b(n)}{@render a(n)}{/snippet}
{x}
