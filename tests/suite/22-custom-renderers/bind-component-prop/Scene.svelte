<svelte:options customRenderer="./renderer.js" />
<script>import Child from './Child.svelte'; let value = $state(1); let child = $state();</script>
<out>{value} {typeof child?.inc}</out>
<Child bind:value bind:this={child} />
