<svelte:options customRenderer={null} />
<script>
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<svelte:head><meta name="m3" content={a} /></svelte:head><section><C4 a={a}><div title={a}>t3a{a}</div><C4 a={2} /></C4>{#key a}<C4 a={3 + 4} b="p3" />{/key}</section><C4 a={2}>{@html "<i>h3</i>"}</C4><div>t3b{a}</div><C4 a={1} />
<style>
	:global(.x) { --mark: c3; }
</style>
