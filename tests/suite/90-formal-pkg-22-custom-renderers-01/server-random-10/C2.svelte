<script>
	import C3 from "./C3.svelte";
	import C6 from "./C6.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
{@html "<i>h2</i>"}<svelte:boundary><div title={b}><div>t2a{b}</div><C6 a={3 + 4} /></div>{#key a}<C3 a={2} b="p2" />{/key}</svelte:boundary>{#each [] as x}<svelte:boundary><section title={x}>t2b{x}</section><section>t2c{b}</section></svelte:boundary>{/each}{@render children?.()}<C3 a={1} />
