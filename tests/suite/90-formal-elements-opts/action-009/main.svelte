<script>
	import { passive } from 'svelte/legacy';
	let { handlers, set_n, set_show } = $props();
	let n = $state(0);
	let show = $state(true);
	set_n((v) => (n = v));
	set_show((v) => (show = v));
</script>

{#if show}
	<div use:passive={['touchstart', () => handlers[n]]}></div>
{/if}
