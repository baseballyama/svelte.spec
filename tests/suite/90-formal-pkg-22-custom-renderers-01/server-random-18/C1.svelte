<script>
	import C2 from "./C2.svelte";
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<C4 a={a} /><C2 a={3 + 4} b="p1"><C5 a={3 + 4} /></C2>{#if a < 2}{#each [3] as x}<section title={x}>t1a{a}</section>{/each}{@html "<i>h1</i>"}{/if}{@render children?.()}<C2 a={1} />
