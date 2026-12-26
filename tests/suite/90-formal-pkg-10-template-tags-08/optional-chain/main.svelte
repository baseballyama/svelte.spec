<script>
	import { probe } from './lib.js';
	let o = $state(undefined);
	let q = $state({ g: null });
</script>

{#snippet a(n)}<i {@attach probe('a' + n)}>a{n}</i>{/snippet}{#snippet b(n)}<b {@attach probe('b' + n)}>b{n}</b><u>{n}</u>{/snippet}<p>{@render o?.f(1)}</p><p>{@render o?.e.g(2)}</p><p>{@render q.g?.f(3)}</p><p>{@render (o?.h)?.(4)}</p><button onclick={() => { o = { f: a, e: { g: b }, h: b }; q = { g: { f: a } } }}>x</button><button onclick={() => { o = { f: b, e: {} }; q = { g: {} } }}>x</button><button onclick={() => { o = null; q = {} }}>x</button>
