<script module>
	export { greet };
</script>

<script>
	let name = 'world';
</script>

{#snippet greet()}hello {name}{/snippet}
