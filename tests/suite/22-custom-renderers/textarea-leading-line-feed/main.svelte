<svelte:options customRenderer="./renderer.js" />
<script>let v = $state('v');</script>
<textarea value="a">
b {v}</textarea><textarea>
c</textarea><textarea>
{v}</textarea>
