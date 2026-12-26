<script>
	import Page from './Page.svelte';
	const steps = [
		{ a: 1, on: true, xs: ['p', 'q'] },
		{ a: 2, on: false, xs: ['q', 'r', 'p'] },
		{ a: 2, on: true, xs: [] }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
