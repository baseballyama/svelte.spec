<script>
	import C2 from "./C2.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
{#key a}<box><box title={b}>t1a{b}</box><box>t1b{a}</box></box>{/key}<C2 a={1} />
