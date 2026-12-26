<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 0, w: '' },
		{ v: '', w: false },
		{ v: 'a', w: 1 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
