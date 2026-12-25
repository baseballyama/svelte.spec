<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { fn } from './values.js';
	import { check } from './renderer.js';

	Object.assign(state, { v: 1, xs: [1, 2], t: null });
	export const set = (values) => Object.assign(state, values);
	export { fn, check };
</script>
<Scene />
