<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let ui = { Card: A, Item: B };
	let other = { Card: C, Item: C };
	const steps = [
		() => { ui.Card = C; },
		() => { ui = other; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<ui.Card /><ui.Item />
