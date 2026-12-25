<script module>
	export let x = $state({ n: 1 });
</script>

{#snippet s(y)}<button onclick={() => (x = y)}>x</button>{/snippet}{@render s(1)}
