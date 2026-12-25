<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	const ui = $state({ Card: A, Item: B });
	const steps = [
		() => { ui.Card = C; },
		() => { ui.Item = null; },
		() => { ui.Item = A; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<ui.Card /><ui.Item />
