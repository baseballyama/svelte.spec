<svelte:options customRenderer="./renderer.js" />
<script>let { children } = $props();</script>
<scene>{@render children()}</scene>
