<svelte:options customRenderer={null} />
<script>
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<svelte:head><meta name="m4" content={a} /></svelte:head>{#if a < 4}{#key a}{@html "<i>h4</i>"}{@html "<i>h4</i>"}{/key}{:else}<div>t4a{a}</div>{/if}<C5 a={1} />
<style>
	:global(.x) { --mark: c4; }
</style>
