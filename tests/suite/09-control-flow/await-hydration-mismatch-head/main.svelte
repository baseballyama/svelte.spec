<script>
	import Head from './Head.svelte';
	const pending = new Promise(() => {});
</script>

{#await $effect.tracking() ? 'client' : pending}<i>server</i><Head />{:then value}<b>{value}</b>{/await}
