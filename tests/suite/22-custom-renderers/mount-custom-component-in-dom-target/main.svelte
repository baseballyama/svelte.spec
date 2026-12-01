<svelte:options customRenderer="./renderer.js" />
<script>let { n = 1 } = $props(); export function get() { return n; }</script>
<box>{n}</box>
