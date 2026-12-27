<svelte:options namespace="html" />
<script>
	import Page from './Page.svelte';
	const steps = [
		{  }
	];
	let i = $state(0);
</script>
<output><Page /></output><button onclick={() => i++}>next</button>
