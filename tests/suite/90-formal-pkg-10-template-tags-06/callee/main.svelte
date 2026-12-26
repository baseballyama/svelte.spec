<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let f = $state(true);
	let n = $state(1);
</script>

{#snippet a(p)}<i>a{p}</i>{/snippet}{#snippet b(p)}<b>b{p}</b>{/snippet}
{#snippet call(s, p)}<p>{@render s(p)}{@render s?.(p + 1)}</p>{/snippet}
{#if true}{@const o = { x: a, y: { z: b } }}{@const l = [a, b]}{@render o.x(1)}{@render o.y.z(2)}{@render l[1](3)}{@render (f ? a : b)(n)}{@render (f && b || a)(n)}{@render o.none?.(4)}{@render call(f ? b : a, n)}{/if}
<button onclick={() => { n = 2 }}>x</button><button onclick={() => { f = false }}>x</button>
