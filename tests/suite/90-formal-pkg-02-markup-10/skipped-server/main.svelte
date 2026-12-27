<script>
	import Page from './Page.svelte';
	const steps = [
		{ f: () => 1 }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
