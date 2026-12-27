<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: '  a  b ', n: 1 },
		{ v: 'c', n: 1 },
		{ v: '<"&>', n: null },
		{ v: 'a b a', n: false }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
