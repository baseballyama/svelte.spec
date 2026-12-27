<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: ['a', { b: 1, c: 0 }, null] },
		{ v: { d: true, e: null } },
		{ v: 0 },
		{ v: 'f  g' },
		{ v: [] },
		{ v: false },
		{ v: undefined }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
