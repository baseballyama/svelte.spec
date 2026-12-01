<svelte:options customRenderer="./renderer.js" />
<script>
	import Dom from './Dom.svelte';
	let { label, children } = $props();
</script>
{#snippet own()}<own>scene</own>{/snippet}
<box>{@render label('a')}{@render children()}</box>
<Dom {own} />
