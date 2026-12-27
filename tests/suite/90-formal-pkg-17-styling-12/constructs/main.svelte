<script>
	import Box from './Box.svelte';
	let x = $state.raw('a');
	let on = $state.raw(true);
	let t = $state.raw('em');
	const steps = [
		() => {  },
		() => { on = false; },
		() => { t = null; },
		() => { x = ''; },
		() => { on = true; t = 'u'; },
		() => { x = 'b'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

{#snippet s(v)}<p>{v}</p><style>p { color: rgb(1, 1, 1); } {v} {@render s(v)}</style>{/snippet}
{#if x}{@const y = x}{@render s(y)}<style>i { color: rgb(1, 1, 1); } {y}</style>{/if}{@html x}
<Box {on}><b>b</b><style>b { color: rgb(2, 2, 2); } {on}</style>{#snippet more()}<style>i { color: rgb(2, 2, 2); } &lt;</style>{/snippet}</Box>
<svelte:element this={t}><style>b { color: rgb(3, 3, 3); } {t}</style><i>i</i></svelte:element>
