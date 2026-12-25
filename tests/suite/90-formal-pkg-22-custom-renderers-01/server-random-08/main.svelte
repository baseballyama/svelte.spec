<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	console.log("s0 " + 1);
</script>
<div>t0a{"m"}</div>{#if 1 < 4}<div title={"m"}><div title={1}>t0b{1}</div></div>{:else}<section title={1}><section>t0c{"m"}</section><div>t0d{"m"}</div></section>{/if}{@html "<i>h0</i>"}<C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
