<svelte:options customRenderer="./renderer.js" />
<script>let items = $state([1, 2, 3]); export function reorder() { items = [3, 1, 2]; }</script>
<list>{#each items as item (item)}<i>{item}</i>{/each}</list>
