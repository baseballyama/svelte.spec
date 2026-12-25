<script module>
	export { a as c, b };
</script>

<script>
	const x = 1;
</script>

{#snippet a(b)}{b}{/snippet}
{#snippet b()}{x}{/snippet}
