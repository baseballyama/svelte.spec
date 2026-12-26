<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let xs = $state(['a', 'b']);
</script>

{#snippet s(p)}{let n = $state(0)}<li {@attach probe(p)}>{p}{n}<button onclick={() => { n += 1 }}>x</button></li>{/snippet}
{#each xs as x}{@render s(x)}{/each}<button onclick={() => { xs = ['a', 'c', 'd'] }}>more</button><button onclick={() => { xs = ['e'] }}>less</button>
