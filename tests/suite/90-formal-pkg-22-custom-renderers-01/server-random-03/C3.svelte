<svelte:options customRenderer="./gl.js" />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<box><svelte:boundary><mesh>t3a{a}</mesh></svelte:boundary><svelte:boundary><mesh>t3b{a}</mesh><mesh>t3c{b}</mesh></svelte:boundary></box>{#each [1, 2] as x}{#if a < 4}<mesh>t3d{b}</mesh><box>t3e{a}</box>{:else}<mesh>t3f{x}</mesh><box title={x}>t3g{a}</box>{/if}<box title={a}><mesh title={x}>t3h{x}</mesh></box>{:else}t3i{a}{/each}{@render children?.()}
<style>
	:global(.x) { --mark: c3; }
</style>
