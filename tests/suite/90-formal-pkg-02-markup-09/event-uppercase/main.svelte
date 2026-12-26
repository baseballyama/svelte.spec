<script>
	import Page from './Page.svelte';
	const steps = [
		{ f: () => 1, v: 'a' },
		{ f: () => 2, v: 'b' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
