<svelte:options customRenderer="./renderer.js" runes={false} />
<script>export let a = 1; $: b = a * 2;</script>
<box>{a} {b}<slot /></box>
