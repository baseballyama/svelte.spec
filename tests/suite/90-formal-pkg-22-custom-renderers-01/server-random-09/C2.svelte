<svelte:options customRenderer={null} />
<script>
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<div><section><section title={a}>t2a{a}</section></section>{#each [1, 2] as x}{@html "<i>h2</i>"}<section>t2b{a}</section>{/each}</div><C4 a={a} /><section>t2c{b}</section>{@render children?.()}<C3 a={1} />
