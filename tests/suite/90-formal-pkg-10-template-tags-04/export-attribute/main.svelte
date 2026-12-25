<script module>
	export { a };
</script>

<script>
	let x = $state(1);
</script>

{#snippet a()}<button onclick={() => x++}>x</button>{/snippet}
