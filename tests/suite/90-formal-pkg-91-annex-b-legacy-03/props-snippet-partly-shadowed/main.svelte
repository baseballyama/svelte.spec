<script module>
	export { s };
</script>

{#snippet s()}{#each [1] as $$props}{$$props}{/each}{$$props.a}{/snippet}
