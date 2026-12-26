<script>
	import { take } from './page.js';

	let tag = $state.raw('pkg-16-09-props');
	let v = $state.raw('x');

	export function set(values) {
		if ('tag' in values) tag = values.tag;
		if ('v' in values) v = values.v;
	}

	export const list = (target) => take({}, target);
</script>

<svelte:element this={tag} foo={v} bar="text" count="n{v}">t</svelte:element>
