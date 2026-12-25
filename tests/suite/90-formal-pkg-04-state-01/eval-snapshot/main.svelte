<script>
	import { tag, show } from './lib.js';

	const p = { a: 1, b: 'x' };
	const n = 5;
	const z = null;
	const u = undefined;
	const f = tag('f');
</script>

<ol>
	<li>{show(() => $state.snapshot?.(p))}</li>
	<li>{show(() => $state.snapshot(p))}</li>
	<li>{show(() => $state.snapshot?.(n))}</li>
	<li>{show(() => $state.snapshot(n))}</li>
	<li>{show(() => $state.snapshot?.(z))}</li>
	<li>{show(() => $state.snapshot?.(u))}</li>
	<li>{show(() => $state.snapshot?.(p).a)}</li>
	<li>{show(() => $state.snapshot(p).a)}</li>
	<li>{show(() => $state.snapshot?.($state.snapshot(n)))}</li>
	<li>{show(() => $state.snapshot?.(f(1, 'a')))}</li>
	<li>{show(() => f?.($state.snapshot?.(n)))}</li>
	<li>{show(() => z?.($state.snapshot(n)))}</li>
	<li>{show(() => u?.(1))}</li>
	<li>{show(() => z(1))}</li>
	<li>{show(() => n?.(1))}</li>
</ol>
