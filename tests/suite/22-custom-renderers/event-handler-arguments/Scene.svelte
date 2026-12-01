<svelte:options customRenderer="./renderer.js" />
<script>function handler(...args) { console.log(this?.name, args); }</script>
<box onpick={handler}></box>
