<script>
	import Page from './Page.svelte';
	const steps = [
		{ o: { defaultValue: 'd', value: null }, c: { checked: null } },
		{ o: { defaultValue: 'd', value: 'a' }, c: { checked: true } },
		{ o: { defaultValue: 'd', value: null }, c: { checked: undefined } },
		{ o: { defaultValue: 'd', value: 0 }, c: { checked: 1 } },
		{ o: { defaultValue: 'd' }, c: {} },
		{ o: { defaultValue: 'd', value: 'b' }, c: { checked: true } },
		{ o: { defaultValue: 'd', value: undefined }, c: { checked: null } }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
