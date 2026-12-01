<svelte:options customRenderer="./renderer.js" />
<script>import Child from './Child.svelte';</script>
<box><Child n={1} /></box>
<Child n={2} />
