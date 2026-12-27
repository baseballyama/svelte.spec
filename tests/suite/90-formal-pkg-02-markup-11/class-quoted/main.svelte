<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: ['a', { b: true }] },
		{ v: { a: 1 } },
		{ v: ['a', null, 0, ['b', 'c']] },
		{ v: [] },
		{ v: [[], null] }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
