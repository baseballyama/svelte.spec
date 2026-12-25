<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { fn } from './values.js';
	import { check } from './renderer.js';

	Object.assign(state, { v: null, w: undefined, o: { p: null, q: undefined }, xs: [1] });
	export const set = (values) => Object.assign(state, values);
	export { fn, check };
</script>
<Scene />
