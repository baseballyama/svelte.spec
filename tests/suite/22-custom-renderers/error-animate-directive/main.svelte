<svelte:options customRenderer="./renderer.js" />
<script>import { flip } from 'svelte/animate'; let items = $state([1]);</script>
{#each items as item (item)}<box animate:flip>{item}</box>{/each}
