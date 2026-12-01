<script>
	import { fade } from 'svelte/transition';
	import Inner from './Inner.svelte';
</script>

<p out:fade={{ duration: 100 }}>top</p>
<Inner />
{#if true}<span out:fade={{ duration: 100 }}>nested</span>{/if}
