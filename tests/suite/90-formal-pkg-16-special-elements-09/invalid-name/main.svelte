<script>
	import { fn, take } from './page.js';

	let x = $state.raw('x1');
	let first = $state.raw('1a');
	let second = $state.raw('div');
	let third = 'a b';
	let show = $state.raw(false);
	let act = fn('act');
	let att = fn('att');
	let p = $state.raw();
	let b = $state.raw();
	let i = $state.raw();
	let one = $state.raw();
	let two = $state.raw();
	let three = $state.raw();

	export function set(values) {
		if ('x' in values) x = values.x;
		if ('first' in values) first = values.first;
		if ('second' in values) second = values.second;
		if ('show' in values) show = values.show;
	}

	export const list = (target) => take({ p, b, i, one, two, three }, target);
</script>

<p use:act bind:this={p}>{x}</p><svelte:boundary><b use:act={x} bind:this={b}>content</b><svelte:boundary><svelte:element this={first} use:act bind:this={one}>first</svelte:element><i bind:this={i}></i>{#snippet failed(error)}inner: {error.name}; {x}{/snippet}</svelte:boundary><svelte:element this={second} {@attach att} bind:this={two}>second</svelte:element>{#snippet failed(error)}outer: {error.name}; {x}{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary>{#if show}<svelte:element this={third} bind:this={three}></svelte:element>{/if}</svelte:boundary>{#snippet failed(error)}rethrown: {error.name}; {x}{/snippet}</svelte:boundary>
