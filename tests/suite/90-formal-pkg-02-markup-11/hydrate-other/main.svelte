<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: 'a', w: null, s: 'color: red; width: 1px', t: null },
		{ v: null, w: 'b', s: null, t: 'top: 1px' },
		{ v: 'c', w: '', s: 'color: blue', t: undefined },
		{ v: '', w: [1], s: undefined, t: 'left: 2px' }
	];
	let i = $state(0);
	// the server renders the first element of steps, and the client begins with the second one
	$effect.pre(() => {
		i = 1;
	});
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
