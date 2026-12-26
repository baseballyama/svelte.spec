<script>
	import { probe } from './lib.js';
	let { id } = $props();
	let k = $state(0);
	export { uses, plain, local as renamed };
</script>

{#snippet uses(x)}<i {@attach probe(id + x)}>{id}{k}{x}</i><button onclick={() => { k += 10 }}>x</button>{/snippet}{#snippet plain(x)}<u>{x}</u>{/snippet}{#snippet local()}<s>{id}{@render plain(id)}</s>{/snippet}{@render uses('own')}
