<script>
	import Page from './Page.svelte';
	const steps = [
		{ t: null, o: { p: null } },
		{ t: 'h1', o: { p: null } }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
