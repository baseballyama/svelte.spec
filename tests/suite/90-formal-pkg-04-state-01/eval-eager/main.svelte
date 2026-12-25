<script>
	import { tag, show } from './lib.js';

	const p = { a: 1, b: 'x' };
	const n = 5;
	const z = null;
	const u = undefined;
	const f = tag('f');
</script>

<ol>
	<li>{show(() => $state.eager?.(n))}</li>
	<li>{show(() => $state.eager(n))}</li>
	<li>{show(() => $state.eager?.(p))}</li>
	<li>{show(() => $state.eager(p))}</li>
	<li>{show(() => $state.eager?.(p).b)}</li>
	<li>{show(() => $state.eager?.(f(n)))}</li>
	<li>{show(() => $state.eager?.($state.snapshot?.(p)))}</li>
	<li>{show(() => f?.($state.eager?.(z)))}</li>
	<li>{show(() => $state.eager?.(u))}</li>
</ol>
