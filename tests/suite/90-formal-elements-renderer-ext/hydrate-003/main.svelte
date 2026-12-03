<script>
	import Scene from './Scene.svelte';
	import { nodesOf } from './nodes.js';
	import C0 from './C0.svelte';

	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

<Scene label="c0" /><C0 />w2
