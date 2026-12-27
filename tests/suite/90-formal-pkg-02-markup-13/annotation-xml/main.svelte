<svelte:options namespace="html" />
<script>
	import Page from './Page.svelte';
	const steps = [
		{ on: true, v: 1 },
		{ on: false, v: 2 },
		{ on: true, v: 3 }
	];
	let i = $state(0);
</script>
<output><Page on={steps[i].on} v={steps[i].v} /></output><button onclick={() => i++}>next</button>
