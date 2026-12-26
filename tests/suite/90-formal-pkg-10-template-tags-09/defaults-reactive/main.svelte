<script>
	import { probe } from './lib.js';
	let n = $state(1);
	let u = $state();
	let on = $state(true);
</script>

{#snippet f(a = n * 10, b = a + 1, { c = a + b } = {})}<p {@attach probe(b)}>{a} {b} {c}</p>{#if on}<i>{a}</i>{/if}{/snippet}{@render f(u)}{@render f(5, u)}{@render f(u, 7, { c: 0 })}<button onclick={() => { n += 1 }}>x</button><button onclick={() => { u = u === undefined ? 100 : undefined }}>x</button><button onclick={() => { n += 1; u = undefined }}>x</button><button onclick={() => { on = !on; n += 1 }}>x</button>
