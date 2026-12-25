<svelte:options customRenderer="./gl.js" />
<script>
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	import C6 from "./C6.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<mesh><C4 a={3 + 4}><mesh>t2a{a}</mesh><mesh title={b}>t2b{a}</mesh></C4><mesh><mesh>t2c{a}</mesh></mesh></mesh><svelte:boundary><mesh><C6 a={a} /><C3 a={a} /></mesh>{#each [3] as x}<box>t2d{b}</box>{/each}</svelte:boundary><C3 a={3 + 4} /><C3 a={1} />
