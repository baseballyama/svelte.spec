<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { fn } from './values.js';
	import { check } from './renderer.js';

	Object.assign(state, { v: "a", w: 2, t: null, o: { p: 1 }, xs: [1, 2, 3] });
	export const set = (values) => Object.assign(state, values);
	export { fn, check };
</script>
<Scene />
