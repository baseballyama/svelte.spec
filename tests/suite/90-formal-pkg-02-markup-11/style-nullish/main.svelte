<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: null },
		{ v: 'color: red' },
		{ v: undefined },
		{ v: 'top: 1px; left: 2px' },
		{ v: null },
		{ v: '' },
		{ v: undefined }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
