<script module>
	export { a };
</script>

{#snippet a(n)}{#if n}{@render b(n - 1)}{/if}{/snippet}
{#snippet b(n)}{@render a(n)}{@render b(n)}{/snippet}
