<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 1, w: undefined },
		{ v: null, w: undefined },
		{ v: false, w: '"x"' },
		{ v: [1, null, 2], w: 0 },
		{ v: '', w: true }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
