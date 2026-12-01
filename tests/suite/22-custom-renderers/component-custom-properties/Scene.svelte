<svelte:options customRenderer="./renderer.js" />
<script>import Inner from './Inner.svelte'; let size = $state(3); export function grow() { size = 4; }</script>
<Inner --color="red" --size={size} />
