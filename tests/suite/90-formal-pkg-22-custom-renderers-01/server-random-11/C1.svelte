<script>
	import C2 from "./C2.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
{#each [3] as x}{#if a < 4}<mesh>t1a{b}</mesh>{:else}<mesh>t1b{x}</mesh><box title={b}>t1c{a}</box>{/if}<box>t1d{x}</box>{:else}t1e{a}{/each}{#each [3] as x}<box>t1f{b}</box>{:else}t1g{b}{/each}<C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
