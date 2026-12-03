<script module>
	const message = 'hello';
	export { one, countdown };
</script>

{#snippet one()}{@render two()}{/snippet}
{#snippet two()}{message}{/snippet}
{#snippet countdown(n)}{n}{#if n > 0}-{@render countdown(n - 1)}{/if}{/snippet}
