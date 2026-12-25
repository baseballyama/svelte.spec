<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let ui = { Card: A };
	let other = { Card: C };
	let show = false;
	const steps = [
		() => { ui.Card = B; },
		() => { show = true; },
		() => { ui = other; },
		() => { show = false; },
		() => { show = true; }
	];
	const next = () => steps.shift()();
</script>

<button onclick={next}>next</button>
<ui.Card />{#if show}<ui.Card />{/if}
