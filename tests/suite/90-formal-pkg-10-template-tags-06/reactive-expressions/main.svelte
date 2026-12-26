<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let o = $state({ x: 1 });
	let k = $state(2);
</script>

{#snippet s(p)}{@const d = p * 2}{let own = $state(p)}<i>{p} {d} {own}</i><button onclick={() => { own += 10 }}>own</button>{/snippet}
{@render s(o.x + k)}<button onclick={() => { k += 1 }}>x</button><button onclick={() => { o = { x: 7 } }}>x</button>
