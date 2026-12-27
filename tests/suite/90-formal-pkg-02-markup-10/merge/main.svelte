<script>
	import Page from './Page.svelte';
	const steps = [
		{ a: { title: 'a', 'data-x': 1 }, b: { lang: 'b' }, v: 'v' },
		{ a: { viewBox: "0 0 2 2" }, b: { title: 'b', lang: 'c' }, v: 2 },
		{ a: { lang: 'x', title: 0 }, b: {}, v: null },
		{ a: null, b: undefined, v: 'w' }
	];
	let i = $state(0);
</script>

<output><Page {...steps[i]} /></output>
<button onclick={() => i++}>next</button>
