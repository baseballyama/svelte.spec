<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 'a', n: 0 },
		{ v: 12, n: 3 },
		{ v: '', n: 4 },
		{ v: false, n: 0 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
