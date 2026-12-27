<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 'color: red; width: 10px; --x: 1', n: 3 },
		{ v: 'COLOR: blue !important; color: green; bogus: 1; width', n: 4 },
		{ v: 'height: 2px; height: 3px;; width: red; --X: a b', n: 4 },
		{ v: { color: 1 }, n: 5 },
		{ v: false, n: 6 },
		{ v: ['color: red', 1], n: 7 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
