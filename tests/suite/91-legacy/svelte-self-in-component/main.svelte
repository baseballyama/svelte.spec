<script>
	import Wrap from './Wrap.svelte';
	export let n = 0;
</script>

<b>{n}</b>
{#if n === 0}<Wrap><svelte:self n={1} /></Wrap>{/if}
