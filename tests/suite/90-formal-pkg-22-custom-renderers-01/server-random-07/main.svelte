<script>
	import C1 from "./C1.svelte";
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head><svelte:boundary><C3 a={1} b="p0"><C1 a={1} b="p0" /><C3 a={1} /></C3>{#key 1}<C2 a={1} b="p0" />{/key}</svelte:boundary><C2 a={2}>{#if 1 < 2}<div title={"m"}>t0a{"m"}</div><div title={1}>t0b{"m"}</div>{/if}<C3 a={2} b="p0"><section>t0c{"m"}</section></C3></C2>{@html "<i>h0</i>"}<C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
