<script>
	import { passive } from 'svelte/legacy';
	let show = $state(true);
</script>

{#if show}
	<div use:passive={['wheel', () => (e) => { e.preventDefault(); console.log('wheel'); }]}></div>
{/if}
<button onclick={() => (show = false)}>hide</button>
