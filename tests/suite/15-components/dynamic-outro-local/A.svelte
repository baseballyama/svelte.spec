<script>
	import { fade } from 'svelte/transition';
</script>

<p out:fade={{ duration: 100 }}>A</p>
{#if true}<span out:fade={{ duration: 100 }}>nested</span>{/if}
