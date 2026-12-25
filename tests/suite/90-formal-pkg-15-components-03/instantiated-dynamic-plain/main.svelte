<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let ui = { Card: A };
	const other = { Card: B };
	let k = $state(1);
	const steps = [
		() => { ui = other; },
		() => { k = 2; },
		() => { ui.Card = C; },
		() => { k = 3; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<ui.Card />{#key k}<ui.Card />{/key}
