<svelte:options namespace="html" />
<script>
	import Page from './Page.svelte';
	const steps = [
		{ on: true }
	];
	let i = $state(0);
</script>
<output><Page on={steps[i].on} /></output><button onclick={() => i++}>next</button>
