<script>
	import { say, custom, logged, objects } from './stores.js';
	const a = custom(0, { init: 1 });
	const b = custom(1, { init: 2, returns: 'object' });
	let s = $state.raw(a);
</script>

<button onclick={() => { s = b }}></button>
<button onclick={() => { a.set(3) }}></button>
<button onclick={() => { b.set(4) }}></button>
<button onclick={() => { s = null; say(() => $s) }}></button>
<button onclick={() => { s = undefined }}></button>
<button onclick={() => { s = a; say(() => $s) }}></button>

{say(() => $s)}
