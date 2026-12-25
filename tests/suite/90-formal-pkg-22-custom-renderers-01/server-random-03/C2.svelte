<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
{#each [3] as x}<C3 a={a} b="p2" />{/each}{#each [1, 2] as x}{#key a}<box title={a}>t2a{b}</box>{/key}<box><mesh title={a}>t2b{a}</mesh><C3 a={2} b="p2" /></box>{/each}<C3 a={1} />
