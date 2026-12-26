<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: false, w: 0 },
		{ v: true, w: [1, 2] },
		{ v: 0, w: null },
		{ v: 1, w: false },
		{ v: null, w: 7 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
