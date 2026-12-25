<svelte:options customRenderer="./renderer.js" />
<script>
	let { p } = $props();
</script>
<c a={p} b="{p}" {...{ d: p }}></c>
