<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	console.log("s0 " + 1);
</script>
<C3 a={1}>{#each [] as x}{@html "<i>h0</i>"}<section>t0a{"m"}</section>{/each}<C2 a={2}><C2 a={2} /></C2></C3><svelte:boundary><C3 a={2} /></svelte:boundary><C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
