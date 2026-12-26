<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
</script>

{#snippet outer(p)}{let n = $state(0)}{#snippet inner(q)}{let m = $state(0)}<i {@attach probe(p + q + n)}>{p}{q}{n}{m}</i><button onclick={() => { n += 1 }}>n</button><button onclick={() => { m += 1 }}>m</button>{/snippet}{@render inner(1)}{@render inner(2)}{/snippet}
{@render outer('a')}{@render outer('b')}
