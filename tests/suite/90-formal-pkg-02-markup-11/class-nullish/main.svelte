<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: null },
		{ v: 'a' },
		{ v: undefined },
		{ v: ['a'] },
		{ v: '' },
		{ v: { b: 1 } },
		{ v: { b: 0 } },
		{ v: 'b' },
		{ v: [] }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
