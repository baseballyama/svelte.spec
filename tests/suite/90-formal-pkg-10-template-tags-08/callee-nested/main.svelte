<script>
	import { probe } from './lib.js';
	import Box from './Box.svelte';
	let f = $state(true);
</script>

{#snippet leaf(n)}<i {@attach probe(n)}>{n}</i>{/snippet}{#snippet a()}{#each [1, 2] as n}{@render leaf(n)}{/each}<Box>{@render leaf(3)}</Box>{/snippet}{#snippet b()}{@render leaf(4)}{/snippet}
<div>{@render leaf(0)}{@render (f ? a : b)()}{@render leaf(5)}</div><button onclick={() => { f = !f }}>x</button>
