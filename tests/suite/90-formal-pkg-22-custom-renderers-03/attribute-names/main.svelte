<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { fn } from './values.js';
	import { check } from './renderer.js';

	Object.assign(state, { v: 1, t: "x", o: { fooBaz: 1, "X-y": "a", READONLY: true, className: "b", htmlFor: "c" } });
	export const set = (values) => Object.assign(state, values);
	export { fn, check };
</script>
<Scene />
