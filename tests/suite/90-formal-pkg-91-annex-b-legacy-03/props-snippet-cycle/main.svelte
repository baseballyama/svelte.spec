<script module>
	export { s };
</script>

{#snippet s(n)}{#if n}{@render t(n - 1)}{/if}{/snippet}
{#snippet t(n)}{@render s(n)}{/snippet}
