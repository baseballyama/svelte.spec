<svelte:options customRenderer={null} />
<script>
	import C5 from "./C5.svelte";
	import C6 from "./C6.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
{#key a}<C6 a={2} b="p4">{@html "<i>h4</i>"}</C6>{/key}{#key a}{#if a < 4}{@html "<i>h4</i>"}{@html "<i>h4</i>"}{:else}<C6 a={2} />{/if}{/key}<section><C5 a={a} b="p4"><div>t4a{a}</div><C6 a={a} b="p4" /></C5></section>{@render children?.()}<C5 a={1} />
