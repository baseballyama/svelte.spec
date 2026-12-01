<svelte:options customRenderer="./renderer2.js" />
<script>import Inner from './Inner.svelte'; let n = $state(1); export function inc() { n += 1; }</script>
<outer><Inner {n} /></outer>
