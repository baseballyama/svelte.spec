<svelte:options customRenderer="./renderer.js" />
<script>let v = $state('a');</script>
<textarea value={v}>child {v}</textarea>
