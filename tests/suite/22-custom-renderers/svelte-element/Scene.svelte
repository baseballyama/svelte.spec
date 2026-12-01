<svelte:options customRenderer="./renderer.js" />
<script>let tag = $state('first'); export function change() { tag = 'second'; }</script>
<svelte:element this={tag} a={1}>x</svelte:element>
<svelte:element this={null} />
