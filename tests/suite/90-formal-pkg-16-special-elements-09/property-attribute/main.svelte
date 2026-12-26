<script>
	import { take } from './page.js';

	let tag = $state.raw('button');
	let v = $state.raw(true);

	export function set(values) {
		if ('tag' in values) tag = values.tag;
		if ('v' in values) v = values.v;
	}

	export const list = (target) => take({}, target);
</script>

<svelte:element this={tag} title={v} disabled={v}>a</svelte:element><button title={v} disabled={v}>b</button>
