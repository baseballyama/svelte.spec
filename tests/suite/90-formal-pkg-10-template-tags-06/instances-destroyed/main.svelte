<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let on = $state(true);
</script>

{#snippet s(p)}{let n = $state(0)}<p {@attach probe(p)}>{p}{n}<button onclick={() => { n += 1 }}>x</button></p>{/snippet}
{#if on}{@render s('a')}{/if}{@render s('b')}<button onclick={() => { on = !on }}>x</button>
