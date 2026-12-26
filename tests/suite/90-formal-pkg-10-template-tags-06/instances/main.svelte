<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
</script>

{#snippet s(p)}{let n = $state(0)}<p {@attach probe(p + n)}>{p}{n}<button onclick={() => { n += 1 }}>x</button></p>{/snippet}
{@render s('a')}{@render s('b')}<div>{@render s('c')}</div>
