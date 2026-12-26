<script>
	import Page from './Page.svelte';
	const steps = [
		{ on: false, o: { p: null } },
		{ on: true, o: { p: null } }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
