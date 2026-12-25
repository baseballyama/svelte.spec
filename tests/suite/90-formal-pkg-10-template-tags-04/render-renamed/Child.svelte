<script module>
	export { a as c, b as a };
</script>

{#snippet a(p)}<i>a{p}</i>{/snippet}
{#snippet b(p)}<b>b{@render a(p)}</b>{/snippet}
