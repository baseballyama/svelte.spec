<script>
	import Red from './Red.svelte';
	import Blue from './Blue.svelte';

	const comps = { Red, Blue };
	let active = $state('Red');
</script>

<button onclick={() => (active = active === 'Red' ? 'Blue' : 'Red')}>toggle</button>
<svelte:component this={comps[active]} />
