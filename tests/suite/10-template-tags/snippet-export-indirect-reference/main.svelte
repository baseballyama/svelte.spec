<script module>
	export { outer };
</script>

<script>
	let name = 'world';
</script>

{#snippet inner()}{name}{/snippet}
{#snippet outer()}{@render inner()}{/snippet}
