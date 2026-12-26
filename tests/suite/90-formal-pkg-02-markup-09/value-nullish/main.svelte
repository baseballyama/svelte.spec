<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: null },
		{ v: 3 },
		{ v: undefined },
		{ v: 7 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
