<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: true },
		{ v: false },
		{ v: 1 },
		{ v: '' },
		{ v: 'x' },
		{ v: null }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
