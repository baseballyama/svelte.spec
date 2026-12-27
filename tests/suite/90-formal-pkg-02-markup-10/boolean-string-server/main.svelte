<script>
	import Page from './Page.svelte';
	const steps = [
		{ o: { required: '', disabled: false, multiple: 0 }, v: '' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
