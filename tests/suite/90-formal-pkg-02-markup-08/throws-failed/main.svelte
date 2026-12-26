<script>
	import Page from './Page.svelte';
	const steps = [
		{ o: { p: { q: 1 } }, r: { p: null } },
		{ o: { p: null }, r: { p: null } }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
