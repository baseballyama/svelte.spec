<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 'a', c: false },
		{ v: 2, c: true },
		{ v: '', c: false }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
