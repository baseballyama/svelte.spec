<script>
	import Inner from './Inner.svelte';
	import Listeners from './Listeners.svelte';
	let show = $state(true);
</script>

<p>outer</p>
{#if show}
	<Listeners />
{/if}
<Inner />
