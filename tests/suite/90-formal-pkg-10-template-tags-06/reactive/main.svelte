<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let a = $state(1);
	let b = $state('b');
</script>

{#snippet inner(q)}<u>{q}</u>{/snippet}
{#snippet s(p, r)}<p {@attach probe(p)}>{p}{#if p > 1}<b>{p}</b>{:else}<i>{p}</i>{/if}{#each [p, r] as x}<em>{x}</em>{/each}{@render inner(p + r)}</p>{/snippet}
{@render s(a, b)}{@render s(5, a)}<button onclick={() => { a += 1 }}>x</button><button onclick={() => { b = 'c' }}>x</button>
