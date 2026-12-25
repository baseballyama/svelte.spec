<script>
	import C1 from "./C1.svelte";
	console.log("s0 " + 1);
</script>
<div>{#each [] as x}{@html "<i>h0</i>"}{:else}t0a{"m"}{/each}{#key 1}{@html "<i>h0</i>"}{/key}</div><C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
