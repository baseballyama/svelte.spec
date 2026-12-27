<script>
	import Page from './Page.svelte';
	const steps = [
		{ on: true, v: 1, w: 2 },
		{ on: false, v: 3, w: 4 }
	];
	let i = $state(0);
</script>
<output><Page on={steps[i].on} v={steps[i].v} w={steps[i].w} /></output><button onclick={() => i++}>next</button>
