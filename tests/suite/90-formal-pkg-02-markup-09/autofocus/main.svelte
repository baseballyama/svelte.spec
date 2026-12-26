<script>
	import Page from './Page.svelte';
	const steps = [
		{ yes: 1, no: '' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
