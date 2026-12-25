<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	console.log("s0 " + 1);
</script>
<section><div>t0a{1}</div>{#each [1, 2] as x}<section>t0b{x}</section>{@html "<i>h0</i>"}{:else}t0c{1}{/each}</section><div><svelte:boundary><C2 a={2} /></svelte:boundary>{#if 1 < 4}<div>t0d{1}</div>{@html "<i>h0</i>"}{:else}<C4 a={3 + 4} /><C2 a={1} />{/if}</div><C3 a={3 + 4} b="p0">{#each [] as x}<section title={"m"}>t0e{1}</section>{:else}t0f{1}{/each}<svelte:boundary><C1 a={3 + 4} /><C3 a={3 + 4} /></svelte:boundary></C3><C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
