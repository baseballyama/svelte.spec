<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

{#snippet s(y)}<button onclick={() => (x = y)}>x</button>{/snippet}{@render s(1)}
