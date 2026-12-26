<script>
	import Page from './Page.svelte';
	const steps = [
		{ o: { p: { q: 1 } } },
		{ o: { p: { q: 2 } } },
		{ o: { p: null } }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
