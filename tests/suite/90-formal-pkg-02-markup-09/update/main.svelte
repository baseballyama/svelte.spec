<script>
	import Page from './Page.svelte';
	const steps = [
		{ a: '1', b: 1, c: true },
		{ a: '1', b: 2, c: true },
		{ a: '2', b: 2, c: false },
		{ a: '2', b: 3, c: false }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
