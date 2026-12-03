<script>
	import Scene from './Scene.svelte';
	import { nodesOf } from './nodes.js';

	// the server's nodes, before hydration claims them (empty when mounted)
	export const api = { before: typeof document === 'undefined' ? [] : nodesOf(document.querySelector('main')) };
</script>

<Scene label="c0" /><article><article>w9<Scene label="c1" /></article></article><Scene label="c2" />
