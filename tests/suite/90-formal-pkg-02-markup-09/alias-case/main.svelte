<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: true, w: 'a' },
		{ v: 0, w: 'b' },
		{ v: 'x', w: 3 },
		{ v: null, w: 'c' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
