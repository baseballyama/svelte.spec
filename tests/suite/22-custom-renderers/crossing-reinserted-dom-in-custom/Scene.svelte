<svelte:options customRenderer="./renderer.js" />
<script>
	import Dom from './Dom.svelte';
	let visible = $state(true);
	let message = $state('hello');
	export function toggle() { visible = !visible; }
	export function set(m) { message = m; }
</script>
<custom>{#if visible}<Dom {message} />{/if}<after></after></custom>
