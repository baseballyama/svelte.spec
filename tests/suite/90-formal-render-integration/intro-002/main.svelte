<script>
	import { act, att, tr } from './directives.js';
	import C0 from './C0.svelte';
	let show = $state(false);
	const cls = 'c';
	const refs = {};
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<div bind:this={refs.e0}>
		<C0 />
	</div>
{/if}
