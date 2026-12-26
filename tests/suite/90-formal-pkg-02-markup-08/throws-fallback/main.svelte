<script>
	import Page from './Page.svelte';
	const steps = [
		{ xs: [1, 2], o: { p: null } },
		{ xs: [], o: { p: null } }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
