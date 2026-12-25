<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	const one = $state({ Card: A });
	const two = $state({ Card: B });
	let ui = one;
	const steps = [
		() => { ui = two; },
		() => { one.Card = C; },
		() => { two.Card = A; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<ui.Card />
