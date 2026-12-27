<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 1, w: 2 },
		{ v: 3, w: '' }
	];
	let i = $state(0);
</script>
<output><Page v={steps[i].v} w={steps[i].w} /></output><button onclick={() => i++}>next</button>
