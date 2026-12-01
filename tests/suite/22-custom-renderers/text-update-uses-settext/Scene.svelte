<svelte:options customRenderer="./renderer.js" />
<script>let n = $state(1); export function inc() { n += 1; }</script>
<t>a {n} b</t>
