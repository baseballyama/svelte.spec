<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let ui = { Card: A };
	const other = { Card: B };
	let X = $state.raw(ui);
	const steps = [
		() => { X = other; },
		() => { other.Card = C; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<X.Card />
