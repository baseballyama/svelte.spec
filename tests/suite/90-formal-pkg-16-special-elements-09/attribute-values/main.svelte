<script>
	import { take } from './page.js';

	let tag = 'div';
	let v = $state.raw(undefined);
	let c = $state.raw(null);

	export function set(values) {
		if ('v' in values) v = values.v;
		if ('c' in values) c = values.c;
	}

	export const list = (target) => take({}, target);
</script>

<svelte:element this={tag} data-v={v} foo={v} class={c}></svelte:element><div data-v={v} foo={v} class={c}></div>
