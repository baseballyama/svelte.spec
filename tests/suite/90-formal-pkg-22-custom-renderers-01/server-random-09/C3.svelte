<script>
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
{#each [1, 2] as x}<svelte:boundary><mesh title={x}>t3a{b}</mesh><box title={b}>t3b{b}</box></svelte:boundary>{#if a < 4}<box>t3c{a}</box><mesh title={x}>t3d{b}</mesh>{/if}{:else}t3e{b}{/each}<C4 a={2}><box><C4 a={2} /></box></C4><C4 a={1} />
<style>
	:global(.x) { --mark: c3; }
</style>
