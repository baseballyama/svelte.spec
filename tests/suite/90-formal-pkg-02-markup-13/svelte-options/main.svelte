<svelte:options namespace="html" />
<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 1 },
		{ v: 2 }
	];
	let i = $state(0);
</script>
<output><Page v={steps[i].v} /></output><button onclick={() => i++}>next</button>
