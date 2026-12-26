<script>
	import Page from './Page.svelte';
	const steps = [
		{ f: () => 1, v: 1 },
		{ f: () => 2, v: 2 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
