<script>
	import { tag, show } from './lib.js';

	const p = { a: 1, b: 'x' };
	const n = 5;
	const z = null;
	const u = undefined;
	const f = tag('f');
</script>

<ol>
	<li>{show(() => $effect.tracking?.())}</li>
	<li>{show(() => $effect.tracking())}</li>
	<li>{show(() => $effect.pending?.())}</li>
	<li>{show(() => $effect.pending())}</li>
	<li>{show(() => f($effect.tracking?.()))}</li>
	<li>{show(() => $state.snapshot?.($effect.pending?.()))}</li>
	<li>{show(() => $state.eager?.($effect.tracking?.()))}</li>
	<li>{show(() => $state?.snapshot?.(p)?.a)}</li>
</ol>
