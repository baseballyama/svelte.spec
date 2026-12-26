<script>
	import Page from './Page.svelte';
	const steps = [
		{ k: 1, xs: ['a', 'b', 'c'], t: 'h1' },
		{ k: 2, xs: ['c', 'a'], t: 'h1' },
		{ k: 2, xs: [], t: 'h2' },
		{ k: 0, xs: ['a'], t: null }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
