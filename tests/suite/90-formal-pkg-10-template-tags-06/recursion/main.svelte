<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let n = $state(2);
	let t = $state([['a', []], ['b', [['c', []]]]]);
</script>

{#snippet down(k)}<i>{k}{#if k > 0}{@render down(k - 1)}{/if}</i>{/snippet}
{#snippet tree(ns)}<ul>{#each ns as v}<li>{v[0]}{@render tree(v[1])}</li>{/each}</ul>{/snippet}
{@render down(n)}{@render tree(t)}<button onclick={() => { n += 1 }}>x</button><button onclick={() => { n = 0 }}>x</button><button onclick={() => { t = [['a', [['x', []]]]] }}>x</button>
