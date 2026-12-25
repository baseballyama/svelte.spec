<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<div title={a}><section><C3 a={2} b="p2" /></section>{#if a < 3}<C3 a={2} />{@html "<i>h2</i>"}{:else}{@html "<i>h2</i>"}{/if}</div><C3 a={1} />
