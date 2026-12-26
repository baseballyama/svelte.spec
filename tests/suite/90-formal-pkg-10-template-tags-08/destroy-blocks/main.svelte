<script>
	import { probe } from './lib.js';
	let on = $state(true);
	let l = $state([1, 2, 3]);
</script>

{#snippet s(n)}<i {@attach probe(n)}><b {@attach probe(n + 'b')}>{n}</b></i>{#if on}<u {@attach probe(n + 'u')}>u</u>{/if}{/snippet}
{#if on}<p>{@render s('if')}</p>{:else}{@render s('else')}{/if}{#each l as n}{@render s(n)}{/each}<button onclick={() => { on = !on }}>x</button><button onclick={() => { l = [4] }}>x</button><button onclick={() => { l = [] }}>x</button>
