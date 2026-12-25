<script>
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<svelte:head><meta name="m3" content={a} /></svelte:head><C4 a={2}><section><C4 a={2} b="p3" /><C5 a={3 + 4} b="p3" /></section></C4><C5 a={3 + 4} /><C4 a={1} />
<style>
	:global(.x) { --mark: c3; }
</style>
