<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: { d: 1, c: 0, b: 'x', a: null, 'e f': [], g: '' }, a: 1, b: true },
		{ v: { a: true, b: undefined, c: false }, a: '', b: false },
		{ v: { x: {}, a: 1, x2: 0 }, a: [], b: '0' },
		{ v: { '': 1, a: 1 }, a: 1, b: 1 },
		{ v: { a: 1, '': 1, b: 1 }, a: 1, b: 1 },
		{ v: {}, a: null, b: 0 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
