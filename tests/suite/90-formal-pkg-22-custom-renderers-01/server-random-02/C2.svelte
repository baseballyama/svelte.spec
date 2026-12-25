<svelte:options customRenderer={null} />
<script>
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:head><meta name="m2" content={a} /></svelte:head>{#key a}<C4 a={2} />{/key}{@html "<i>h2</i>"}<C3 a={1} />
