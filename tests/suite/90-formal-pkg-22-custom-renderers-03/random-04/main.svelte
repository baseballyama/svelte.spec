<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { fn } from './values.js';
	import { check } from './renderer.js';

	Object.assign(state, { v: null, w: "b", t: "", o: { p: "z", "a-B": 0 }, xs: [3, 2] });
	export const set = (values) => Object.assign(state, values);
	export { fn, check };
</script>
<Scene />
