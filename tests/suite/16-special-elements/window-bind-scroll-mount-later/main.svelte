<script>
	import './window-globals.js';
	import Child from './Child.svelte';
	let show = $state(false);
	let y = $state(99);
	$effect.pre(() => {
		const original = globalThis.scrollTo;
		globalThis.scrollTo = (a, b) => console.log('scrollTo ' + a + ' ' + b);
		return () => (globalThis.scrollTo = original);
	});
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}<Child bind:y />{/if}
<output>{y}</output>
