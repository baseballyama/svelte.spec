<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 't' },
		{ v: 'u' },
		{ v: 'w' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
