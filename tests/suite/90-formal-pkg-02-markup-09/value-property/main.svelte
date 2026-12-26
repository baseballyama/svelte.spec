<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 'a' },
		{ v: 12 },
		{ v: null },
		{ v: ' b ' },
		{ v: false },
		{ v: undefined },
		{ v: 0 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
