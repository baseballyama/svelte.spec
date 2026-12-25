<svelte:options customRenderer="./gl.js" />
<script>
	import Dom from "./Dom.svelte";
	let { a = 0, children } = $props();
	console.log("scene" + a);
	console.log(null.x);
</script>
<box>{@render children?.()}<Dom /></box>{null.x}
<style>
	:global(.x) { --mark: scene; }
</style>
