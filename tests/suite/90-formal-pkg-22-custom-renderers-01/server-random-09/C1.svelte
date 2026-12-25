<script>
	import C2 from "./C2.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<svelte:head><meta name="m1" content={a} /></svelte:head><svelte:boundary><svelte:boundary><C2 a={2} /></svelte:boundary>{#if a < 3}<section>t1a{a}</section>{:else}<C4 a={3 + 4} b="p1" />{/if}</svelte:boundary><C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
