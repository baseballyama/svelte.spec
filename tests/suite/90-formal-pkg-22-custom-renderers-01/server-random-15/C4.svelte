<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<section><div>t4a{b}</div><svelte:boundary><div>t4b{a}</div><section>t4c{b}</section></svelte:boundary></section>{@html "<i>h4</i>"}{@html "<i>h4</i>"}
