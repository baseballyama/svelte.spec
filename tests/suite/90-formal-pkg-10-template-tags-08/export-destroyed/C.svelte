<script>
	import { probe } from './lib.js';
	let k = $state(0);
	export { f };
</script>

{#snippet f(x)}<i {@attach probe(x)}>{x}{k}</i>{/snippet}<button onclick={() => { k += 1 }}>k</button>
