<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 1 },
		{ v: 0 },
		{ v: 'x' },
		{ v: '' },
		{ v: true },
		{ v: null },
		{ v: [] },
		{ v: undefined }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
