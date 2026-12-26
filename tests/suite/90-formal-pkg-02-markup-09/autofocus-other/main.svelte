<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: true }
	];
	let i = $state(-1);
</script>

<output>{#if i >= 0}<Page {...steps[i]} />{/if}</output>
<button onclick={() => i++}>next</button>
