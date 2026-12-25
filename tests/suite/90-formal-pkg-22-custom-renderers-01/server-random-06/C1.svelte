<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
{#key a}<mesh><box title={b}>t1a{a}</box><mesh title={a}>t1b{a}</mesh></mesh>{/key}<box title={a}><C3 a={3 + 4} />{#if a < 2}<C3 a={a} /><C4 a={a} />{:else}<box>t1c{b}</box><C4 a={3 + 4} b="p1" />{/if}</box><svelte:boundary>{#each [] as x}<C3 a={2} />{/each}</svelte:boundary>{@render children?.()}<C2 a={1} />
