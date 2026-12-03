<script>
	import Scene from './Scene.svelte';
	import { nodesOf } from './nodes.js';

	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

w6<Scene label="c0" /><Scene label="c1" />
