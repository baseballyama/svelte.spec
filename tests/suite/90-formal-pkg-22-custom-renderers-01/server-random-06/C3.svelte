<script>
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<box><mesh>t3a{b}</mesh></box><svelte:boundary><box title={a}><C5 a={3 + 4} /><C4 a={a} b="p3" /></box></svelte:boundary>{@render children?.()}<C4 a={1} />
