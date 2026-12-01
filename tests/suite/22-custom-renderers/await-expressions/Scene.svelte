<svelte:options customRenderer="./renderer.js" />
<script>let { promise } = $props(); const value = $derived(await promise);</script>
<a>{value}</a>
