<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: '' },
		{ v: false },
		{ v: '' },
		{ v: 'x' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
