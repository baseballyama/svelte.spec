<script>
	import Child from './Child.svelte';
	import { reset } from './renderer.js';
	export const rstate = reset();
	let visible = $state(true);
	let message = $state('hello');
	export function toggle() { visible = !visible; }
	export function set(m) { message = m; }
</script>
<div><p>before</p>{#if visible}text: <Child {message} />{/if}<p>after</p></div>
