<script module>
	export let x = $state({ n: 1 });
</script>

{#snippet s(x)}{x.n}<button onclick={() => (x.n = 1)}>x</button>{/snippet}{@render s({ n: 1 })}
