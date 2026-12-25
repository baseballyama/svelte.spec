<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
{#each [1, 2] as x}<mesh>t3a{x}</mesh>{:else}t3b{a}{/each}<svelte:boundary><svelte:boundary><mesh>t3c{b}</mesh></svelte:boundary></svelte:boundary>{#if a < 4}{#key a}<box>t3d{b}</box><box>t3e{a}</box>{/key}<mesh title={a}><mesh>t3f{b}</mesh><mesh>t3g{a}</mesh></mesh>{/if}{@render children?.()}
