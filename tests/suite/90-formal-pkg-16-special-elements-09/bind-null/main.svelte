<script>
	import { take } from './page.js';

	let tag = $state.raw(null);
	let show = $state.raw(false);
	let x = $state.raw();
	let y = $state.raw();

	export function set(values) {
		if ('tag' in values) tag = values.tag;
		if ('show' in values) show = values.show;
	}

	export const assign_x = () => (x = 'other');

	export const assign_y = () => (y = 'other');

	export const list = (target) => take({ x, y }, target);
</script>

<svelte:element this={tag} bind:this={x}></svelte:element>{#if show}<svelte:element this={tag} bind:this={y}>y</svelte:element>{/if}
