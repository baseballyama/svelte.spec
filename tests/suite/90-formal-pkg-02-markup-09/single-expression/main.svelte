<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: true },
		{ v: 0 },
		{ v: null },
		{ v: false },
		{ v: 1 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
