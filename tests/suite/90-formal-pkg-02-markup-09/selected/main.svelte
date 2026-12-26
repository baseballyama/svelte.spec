<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 1, w: false },
		{ v: '', w: 'x' },
		{ v: null, w: 0 },
		{ v: true, w: true }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
