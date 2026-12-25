<script>
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<box>t2a{a}</box><C4 a={2} b="p2" />{#key a}{#if a < 1}<C4 a={a} b="p2" />{:else}<C4 a={2} /><C3 a={3 + 4} />{/if}<C3 a={2} b="p2" />{/key}{@render children?.()}<C3 a={1} />
