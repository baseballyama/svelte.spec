<svelte:options customRenderer={null} />
<script>import { flip } from 'svelte/animate'; let items = $state([1]);</script>
{#each items as item (item)}<div animate:flip>{item}</div>{/each}
