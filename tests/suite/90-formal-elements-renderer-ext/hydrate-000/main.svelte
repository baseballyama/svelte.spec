<script>
	import Scene from './Scene.svelte';
	import { nodesOf } from './nodes.js';
	import C0 from './C0.svelte';

	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

<C0 /><Scene label="c1" /><div>w9<div><Scene label="c2" /><Scene label="c3" /></div></div>
