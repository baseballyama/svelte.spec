<script>
	import { writable } from 'svelte/store';
	import { tag, show } from './lib.js';

	const p = { a: 1, b: 'x' };
	const n = 5;
	const z = null;
	const u = undefined;
	const f = tag('f');
	const state = writable({ id: 7, raw: tag('raw'), snapshot: tag('snapshot') });
</script>

<ol>
	<li>{show(() => $state(0))}</li>
	<li>{show(() => $state.raw(0))}</li>
	<li>{show(() => $state(0, 1))}</li>
	<li>{show(() => $state?.(0))}</li>
	<li>{show(() => $state.raw?.(0))}</li>
	<li>{show(() => $state['raw'](0))}</li>
	<li>{show(() => $state.snapshot(n))}</li>
	<li>{show(() => $state.foo)}</li>
	<li>{show(() => $state(f(1)))}</li>
</ol>
