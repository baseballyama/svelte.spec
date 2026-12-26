<script>
	import { probe } from './lib.js';
	import C from './C.svelte';
	let on = $state(true);
	let n = $state(1);
</script>

{#snippet leaf(k)}<i {@attach probe(k + n)}>{k}{n}</i>{/snippet}{#snippet outer()}<p>{@render leaf('o')}</p>{/snippet}
{@render (on ? outer : null)?.()}{#if on}<C s={leaf} />{/if}{@render leaf('m')}<button onclick={() => { on = !on }}>x</button><button onclick={() => { n += 1 }}>x</button>
