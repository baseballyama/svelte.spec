<svelte:options namespace="html" />
<script>
	import Page from './Page.svelte';
	const steps = [
		{ tag: 'circle' },
		{ tag: 'path' }
	];
	let i = $state(0);
</script>
<output><Page tag={steps[i].tag} /></output><button onclick={() => i++}>next</button>
