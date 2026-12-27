<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: null, o: {} },
		{ v: 'a', o: { class: 'a' } },
		{ v: undefined, o: {} },
		{ v: ['a'], o: { class: { a: 1 } } },
		{ v: { b: 0 }, o: { class: null } },
		{ v: 'b', o: { class: 'b' } },
		{ v: '', o: { class: '' } }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
