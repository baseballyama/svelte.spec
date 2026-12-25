<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { fn } from './values.js';
	import { check } from './renderer.js';

	Object.assign(state, { v: false, w: 2, t: "", o: { p: null, Qq: "x" }, xs: [3, 2] });
	export const set = (values) => Object.assign(state, values);
	export { fn, check };
</script>
<Scene />
