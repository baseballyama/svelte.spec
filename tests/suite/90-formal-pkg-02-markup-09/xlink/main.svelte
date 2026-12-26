<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: '#x' },
		{ v: 1 },
		{ v: '#z' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
