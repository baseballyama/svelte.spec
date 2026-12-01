<svelte:options customRenderer="./renderer.js" />
<script>import Dom from './Dom.svelte'; let { snippet } = $props();</script>
<box><Dom {snippet} /></box>
