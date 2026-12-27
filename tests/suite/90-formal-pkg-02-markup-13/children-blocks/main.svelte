<svelte:options namespace="html" />
<script>
	import Page from './Page.svelte';
	const steps = [
		{ on: true, v: 1, xs: [1, 2] },
		{ on: false, v: 2, xs: [] },
		{ on: true, v: 3, xs: [2] }
	];
	let i = $state(0);
</script>
<output><Page on={steps[i].on} v={steps[i].v} xs={steps[i].xs} /></output><button onclick={() => i++}>next</button>
