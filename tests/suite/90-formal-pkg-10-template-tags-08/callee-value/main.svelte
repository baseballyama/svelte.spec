<script>
	import { probe } from './lib.js';
	let o = $state({ f: undefined });
</script>

{#snippet a(p)}{let x = $state(0)}<i {@attach probe(p)}>{p}{x}</i><button onclick={() => { x += 1 }}>x</button>{/snippet}{#snippet b(p)}<b {@attach probe(p + 'b')}>{p}</b>{/snippet}
{#if o.f}{@render o.f('p')}{/if}<button onclick={() => { o = { f: a } }}>a</button><button onclick={() => { o = { f: b } }}>b</button>
