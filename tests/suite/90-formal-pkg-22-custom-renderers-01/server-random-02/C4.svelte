<svelte:options customRenderer={null} />
<script>
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<svelte:head><meta name="m4" content={a} /></svelte:head><svelte:boundary>{#each [] as x}<section>t4a{x}</section>{/each}{#key a}<div>t4b{b}</div>{/key}</svelte:boundary>{#if a < 3}<section><section>t4c{b}</section>{@html "<i>h4</i>"}</section>{#key a}<div>t4d{a}</div>{/key}{:else}{#each [] as x}<C5 a={2} />{/each}{/if}<div><div title={a}><C5 a={3 + 4} /><C5 a={a} b="p4" /></div><C5 a={2} b="p4" /></div>{@render children?.()}<C5 a={1} />
<style>
	:global(.x) { --mark: c4; }
</style>
