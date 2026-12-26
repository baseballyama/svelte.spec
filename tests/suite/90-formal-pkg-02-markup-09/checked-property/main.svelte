<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: true },
		{ v: '' },
		{ v: 'a' },
		{ v: null }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
