<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	import C2 from "./C2.svelte";
	import C4 from "./C4.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head>{#if 1 < 1}{#key 1}<section>t0a{"m"}</section>{/key}{/if}{#key 1}<section>t0b{1}</section>{@html "<i>h0</i>"}{/key}{#if 1 < 1}<C2 a={2} b="p0" />{:else}<C4 a={1} b="p0" /><svelte:boundary><section>t0c{"m"}</section><C4 a={3 + 4} b="p0" /></svelte:boundary>{/if}<C1 a={1} />
