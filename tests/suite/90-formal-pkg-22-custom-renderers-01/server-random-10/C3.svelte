<svelte:options customRenderer="./gl.js" />
<script>
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
	import C6 from "./C6.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<C6 a={a}><C4 a={3 + 4} /><svelte:boundary><C6 a={a} /><C5 a={2} b="p3" /></svelte:boundary></C6>{#key a}<box title={b}><C5 a={a} /></box>{/key}{@render children?.()}<C4 a={1} />
