<script>
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
{#each [3] as x}<mesh><C4 a={2} b="p3" /></mesh><mesh title={a}><mesh>t3a{a}</mesh></mesh>{/each}<C4 a={3 + 4} />{@render children?.()}<C4 a={1} />
<style>
	:global(.x) { --mark: c3; }
</style>
