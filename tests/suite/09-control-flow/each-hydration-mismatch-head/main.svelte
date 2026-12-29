<script>
	import Head from './Head.svelte';
</script>

{#each $effect.tracking() ? [] : ['server'] as item}<i>{item}</i><Head />{:else}<b>client</b>{/each}
