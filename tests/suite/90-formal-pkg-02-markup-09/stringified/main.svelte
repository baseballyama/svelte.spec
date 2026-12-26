<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: false },
		{ v: 0 },
		{ v: null },
		{ v: [1, 2] },
		{ v: '' },
		{ v: undefined },
		{ v: true }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
