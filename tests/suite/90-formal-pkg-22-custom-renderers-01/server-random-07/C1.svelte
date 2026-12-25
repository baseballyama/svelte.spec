<svelte:options customRenderer="./gl.js" />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<C3 a={2} />{#if a < 3}{#if a < 3}<C3 a={a} />{:else}<mesh title={b}>t1a{a}</mesh>{/if}{:else}{#key a}<C3 a={a} /><C2 a={3 + 4} b="p1" />{/key}{/if}{@render children?.()}<C2 a={1} />
