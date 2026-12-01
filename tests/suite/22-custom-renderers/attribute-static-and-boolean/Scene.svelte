<svelte:options customRenderer="./renderer.js" />
<script>let n = $state(1); export function inc() { n += 1; }</script>
<box a="x" b="" c d="{n}" e="a{n}b{n}"></box>
