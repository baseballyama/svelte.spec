<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: '0 0 1 1' },
		{ v: '0 0 2 2' },
		{ v: null },
		{ v: 'c' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
