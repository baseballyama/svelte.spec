<script>
	import { tag, show } from './lib.js';

	const p = { a: 1, b: 'x' };
	const n = 5;
	const z = null;
	const u = undefined;
	const f = tag('f');
	const value = undefined;
</script>

<ol>
	<li>{show(($state) => $state(n), value)}</li>
	<li>{show(($state) => $state(1, 2), value)}</li>
	<li>{show(($state) => $state(), value)}</li>
	<li>{show(($state) => $state?.(n), value)}</li>
	<li>{show(($state) => $state.raw(n), value)}</li>
	<li>{show(($state) => $state.snapshot(n), value)}</li>
	<li>{show(($state) => $state.snapshot?.(n), value)}</li>
	<li>{show(($state) => $state.foo, value)}</li>
	<li>{show(($state) => $state, value)}</li>
	<li>{show(($state) => $state['raw'](n), value)}</li>
</ol>
