<script>
	import { probe } from './lib.js';
	let f = $state(0);
	let n = $state(1);
</script>

{#snippet a(n)}<i {@attach probe('a' + n)}>a{n}</i>{/snippet}{#snippet b(n)}<b {@attach probe('b' + n)}>b{n}</b><u>{n}</u>{/snippet}<p>[{@render (f % 2 ? b : a)(n)}]</p><s>{n}</s><button onclick={() => { f += 1 }}>x</button><button onclick={() => { n += 1 }}>x</button><button onclick={() => { f += 2 }}>x</button><button onclick={() => { f += 1; n += 1 }}>x</button>
