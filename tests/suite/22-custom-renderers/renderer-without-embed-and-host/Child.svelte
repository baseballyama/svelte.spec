<svelte:options customRenderer="./renderer2.js" />
<script>let { n, children } = $props();</script>
<child>{n}{@render children?.()}</child>
