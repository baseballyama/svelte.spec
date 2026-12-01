<svelte:options customElement="cr-scene-b" customRenderer="./renderer.js" />
<script>let { n = 1 } = $props();</script>
<box>{n}</box>
<style>box { color: red; }</style>
