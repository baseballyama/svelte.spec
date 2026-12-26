<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 'a', c: 1 },
		{ v: 2, c: 0 },
		{ v: 'b', c: true },
		{ v: 4, c: false }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
