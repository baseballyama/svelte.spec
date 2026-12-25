<script>
	import Scene from './Scene.svelte';
	import { state } from './state.svelte.js';
	import { fn } from './values.js';
	import { check } from './renderer.js';

	Object.assign(state, { v: 0, t: "x", o: { p: 0, value: 0, checked: 0, selected: 0, disabled: 0 } });
	export const set = (values) => Object.assign(state, values);
	export { fn, check };
</script>
<Scene />
