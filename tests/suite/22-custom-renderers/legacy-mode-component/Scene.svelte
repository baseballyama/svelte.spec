<svelte:options customRenderer="./renderer.js" runes={false} />
<script>import Child from './Child.svelte'; export let a = 1; $: b = a * 2;</script>
<Child>{a} {b}<n slot="named">named</n></Child>
