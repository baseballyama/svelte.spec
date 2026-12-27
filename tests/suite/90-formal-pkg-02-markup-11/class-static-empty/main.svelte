<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: null },
		{ v: 'color: red' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
