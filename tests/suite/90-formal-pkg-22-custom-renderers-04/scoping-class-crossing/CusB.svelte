<svelte:options customRenderer="./b.js" />
<script>
	let { c } = $props();
</script>
<box class={c}></box><i class={c}></i>
<style>i { x: y }</style>
