<script>
	import Head from './Head.svelte';
</script>

{#if $effect.tracking()}<b>client</b>{:else}<i>server</i><Head />{/if}
