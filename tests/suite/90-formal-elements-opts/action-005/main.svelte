<script>
	import { nonpassive } from 'svelte/legacy';
	let { handlers, set_n, set_show } = $props();
	let n = $state(0);
	let show = $state(true);
	set_n((v) => (n = v));
	set_show((v) => (show = v));
</script>

{#if show}
	<div use:nonpassive={['wheel', () => handlers[n]]}></div>
{/if}
