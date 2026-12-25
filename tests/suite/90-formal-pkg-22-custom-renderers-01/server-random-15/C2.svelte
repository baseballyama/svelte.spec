<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<C3 a={3 + 4} b="p2" />{#each [] as x}<box><C3 a={2} /></box>{#each [3] as x}<mesh>t2a{b}</mesh><box>t2b{x}</box>{:else}t2c{a}{/each}{:else}t2d{b}{/each}<mesh title={b}>{#if a < 1}<box title={b}>t2e{b}</box><mesh>t2f{a}</mesh>{/if}</mesh>{@render children?.()}<C3 a={1} />
