<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { fn } from './values.js';
	import { check } from './renderer.js';

	Object.assign(state, { v: "", w: 2, t: "box", o: { p: "z", "a-B": 0 }, xs: [1] });
	export const set = (values) => Object.assign(state, values);
	export { fn, check };
</script>
<Scene />
