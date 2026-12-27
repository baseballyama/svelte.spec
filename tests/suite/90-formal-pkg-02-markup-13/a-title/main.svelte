<svelte:options namespace="html" />
<script>
	import Page from './Page.svelte';
	const steps = [
		{ on: true, tag: 'g' },
		{ on: false, tag: 'g' },
		{ on: true, tag: 'text' }
	];
	let i = $state(0);
</script>
<output><Page on={steps[i].on} tag={steps[i].tag} /></output><button onclick={() => i++}>next</button>
