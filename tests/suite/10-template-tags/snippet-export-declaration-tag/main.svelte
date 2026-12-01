<script module>
	export { greet };
</script>

{const name = 'world'}
{#snippet greet()}hello {name}{/snippet}
