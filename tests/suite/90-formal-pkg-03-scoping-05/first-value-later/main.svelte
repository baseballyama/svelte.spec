<script>
	import { say, custom, logged, objects } from './stores.js';
	const s = custom(0, { first: [] });
	say(() => $s);
</script>

<button onclick={() => { say(() => $s) }}></button>
<button onclick={() => { s.set(2) }}></button>
<button onclick={() => { say(() => $s) }}></button>

{say(() => $s)}
