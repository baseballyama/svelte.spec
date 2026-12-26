<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 1, w: '<b>x</b>' },
		{ v: '1', w: '<b>x</b>' },
		{ v: null, w: undefined },
		{ v: undefined, w: null },
		{ v: [1, null, [2, 3]], w: 0 },
		{ v: { k: 1 }, w: false },
		{ v: '<!--n-->&amp;', w: '' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
