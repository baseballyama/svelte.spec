<svelte:options customRenderer="./renderer.js" runes={false} />
<script>import Dom from './Dom.svelte';</script>
<box><Dom let:v><mesh>default {v}</mesh></Dom></box>
