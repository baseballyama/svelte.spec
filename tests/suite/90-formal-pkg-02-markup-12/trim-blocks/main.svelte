<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 1, tag: 'i' },
		{ v: 2, tag: 'b' },
		{ v: 3, tag: 'b' }
	];
	let i = $state(0);
</script>
<output><Page v={steps[i].v} tag={steps[i].tag} /></output><button onclick={() => i++}>next</button>
