<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: false },
		{ v: 0 },
		{ v: true },
		{ v: -12 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
