<svelte:options customRenderer="./gl.js" />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s5 " + a);
</script>
<svelte:boundary>{#each [] as x}<box>t5a{b}</box>{/each}</svelte:boundary><box><box>t5b{a}</box></box>
<style>
	:global(.x) { --mark: c5; }
</style>
