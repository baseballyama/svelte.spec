<script>
	import { take } from './page.js';

	let tag = $state.raw('DIV');
	let x = $state.raw('one');

	export function set(values) {
		if ('tag' in values) tag = values.tag;
		if ('x' in values) x = values.x;
	}

	export const list = (target) => take({}, target);
</script>

<svelte:element this={tag} data-x={x}>a{x}<i>b</i></svelte:element><svg><svelte:element this={tag} data-x={x}><g></g></svelte:element></svg>
