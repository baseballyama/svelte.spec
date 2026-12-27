<script>
	import Page from './Page.svelte';
	const steps = [
		{ o: { class: 'a' } },
		{ o: {} },
		{ o: { class: ['b'] } },
		{ o: null }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
