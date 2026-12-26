<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let a = $state(1);
</script>

{#if true}{@const f = s}{@const o = { x: a > 1 ? t : s }}{let g = $state(s)}{@render f('f')}{@render o.x('o')}{@render g('g')}<button onclick={() => { g = t }}>g</button>{#snippet s(p)}<i>{p}{a}</i>{/snippet}{#snippet t(p)}<b>{p}{a}</b>{/snippet}{/if}<button onclick={() => { a += 1 }}>x</button>
