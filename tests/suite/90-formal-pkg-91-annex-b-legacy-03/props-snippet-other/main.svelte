<script module>
	export { s };
</script>

{#snippet s()}{@render t()}{/snippet}
{#snippet t()}a{/snippet}
{$$props.a}{$$restProps.b}
