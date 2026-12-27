<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: ['a', 0, 7, null, 'b c', undefined, false, '', -1], a: true },
		{ v: [['a', ['b', [{ c: 1, d: 0 }, 'e']]], [], {}, [0, ['']], 'f'], a: 0 },
		{ v: [true, 'a', true], a: 'x' },
		{ v: [[[]], [false], { x: '' }], a: null }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
