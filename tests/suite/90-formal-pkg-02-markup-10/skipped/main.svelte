<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 1, f: () => 1 },
		{ v: 'b', f: 's' },
		{ v: 2, f: () => 2 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
