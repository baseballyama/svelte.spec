<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head>{#key 1}<section><section title={1}>t0a{"m"}</section><section title={"m"}>t0b{"m"}</section></section>{/key}<div>{@html "<i>h0</i>"}</div><div><C2 a={3 + 4} b="p0"><C2 a={2} b="p0" /><C3 a={1} /></C2><div title={"m"}><C4 a={3 + 4} /></div></div><C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
