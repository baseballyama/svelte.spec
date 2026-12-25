<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let X = $state(A);
	const ui = $state({ Card: A });
	let show = $state(false);
	let k = $state(1);
	const steps = [
		() => { X = B; ui.Card = C; },
		() => { show = true; },
		() => { X = C; ui.Card = null; },
		() => { show = false; X = A; ui.Card = B; },
		() => { k = 2; X = B; },
		() => { show = true; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
{#if show}<X /><ui.Card />{/if}{#key k}<X />{/key}
