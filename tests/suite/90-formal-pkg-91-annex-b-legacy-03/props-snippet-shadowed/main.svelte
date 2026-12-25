<script module>
	export { s };
</script>

{#snippet s($$props)}{$$props.a}{#each [1] as $$restProps}{$$restProps}{/each}{(($$restProps) => $$restProps)(1)}{/snippet}
