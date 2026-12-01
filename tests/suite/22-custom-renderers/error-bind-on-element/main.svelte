<svelte:options customRenderer="./renderer.js" />
<script>let v = $state('');</script>
<input bind:value={v} />
