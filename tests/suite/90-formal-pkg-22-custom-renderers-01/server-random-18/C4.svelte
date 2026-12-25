<script>
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<C5 a={3 + 4} b="p4" /><box>t4a{a}</box><box>t4b{b}</box>{@render children?.()}<C5 a={1} />
<style>
	:global(.x) { --mark: c4; }
</style>
