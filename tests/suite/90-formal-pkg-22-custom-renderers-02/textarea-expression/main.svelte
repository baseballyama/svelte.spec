<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { roots, show } from './renderer.js';

	Object.assign(state, {"v":"a","w":"\nb"});
	export const set = (values) => Object.assign(state, values);
	export const content = () => show(roots.at(-1));
</script>
<Scene />
