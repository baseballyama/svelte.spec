<script>
	import C1 from "./C1.svelte";
	import C3 from "./C3.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head>{#if 1 < 2}<div><section>t0a{"m"}</section></div>{#if 1 < 1}{@html "<i>h0</i>"}{/if}{:else}<div><C3 a={1} b="p0" /></div>{/if}<C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
