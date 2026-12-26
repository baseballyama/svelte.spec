<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let a = $state(1);
	let xs = $state([1, 2]);
	let on = $state(true);
</script>

{#snippet s(p)}{let n = $state(0)}<em {@attach probe(p)}>{p}{n}<button onclick={() => { n += 1 }}>x</button>{#if p > 2}<b>{p}</b>{/if}</em>{/snippet}
{#if a}<div>{a}{#each xs as x}<section>{#if on}{@render s(x + a)}{:else}<u>{x}</u>{/if}</section>{/each}</div>{/if}<button onclick={() => { a += 1 }}>a</button><button onclick={() => { xs = [5, 2, 3] }}>xs</button><button onclick={() => { on = !on }}>on</button>
