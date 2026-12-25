<script module>
	const read = () => typeof name;
</script>

<script>
	const x = 1;
</script>

{#snippet name()}{x}{/snippet}
<i>{typeof name}</i>{@render name()}
