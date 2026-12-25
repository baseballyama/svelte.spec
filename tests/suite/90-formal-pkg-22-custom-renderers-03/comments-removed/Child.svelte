<svelte:options customRenderer="./renderer.js" />
<script>
	let { children } = $props();
</script>
<!--note 9-->{@render children()}<!--note 10-->
