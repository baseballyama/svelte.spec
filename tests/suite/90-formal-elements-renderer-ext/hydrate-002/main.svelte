<script>
	import Scene from './Scene.svelte';
	import { nodesOf } from './nodes.js';

	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

w9
