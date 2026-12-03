<script>
	import Scene from './Scene.svelte';
	import { nodesOf } from './nodes.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';

	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

<div><Scene label="c0" /></div><C0 /><section><Scene label="c2" /><C1 /></section>
