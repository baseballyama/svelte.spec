<script>
	import C2 from "./C2.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<section title={a}><C4 a={2} /></section><C2 a={a} b="p1" /><C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
