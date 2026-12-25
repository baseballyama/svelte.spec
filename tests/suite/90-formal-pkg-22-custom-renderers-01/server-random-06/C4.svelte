<script>
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<mesh>t4a{b}</mesh><C5 a={2} b="p4" />{@render children?.()}<C5 a={1} />
<style>
	:global(.x) { --mark: c4; }
</style>
