<svelte:options customRenderer="./renderer2.js" />
<script>let { children } = $props();</script>
<c>{@render children()}</c>
