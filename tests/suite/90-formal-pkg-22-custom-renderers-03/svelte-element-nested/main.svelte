<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { fn } from './values.js';
	import { check } from './renderer.js';

	Object.assign(state, { t: "a", w: "p", xs: ["x", "y"] });
	export const set = (values) => Object.assign(state, values);
	export { fn, check };
</script>
<Scene />
