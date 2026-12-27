<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: '\nx' },
		{ v: '\n\ny' },
		{ v: 'z' },
		{ v: '\n' }
	];
	let i = $state(0);
</script>
<output><Page v={steps[i].v} /></output><button onclick={() => i++}>next</button>
