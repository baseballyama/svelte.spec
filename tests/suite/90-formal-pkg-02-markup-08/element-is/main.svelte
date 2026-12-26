<script>
	import Page from './Page.svelte';
	const steps = [
		{ x: '1' },
		{ x: '' },
		{ x: '2' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
