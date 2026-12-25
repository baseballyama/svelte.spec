<script>
	import { say, custom, logged, objects } from './stores.js';
	const s = custom(0, { first: [1, 2, 3] });
	const d = $derived($s);
</script>

<button onclick={() => { s.set(4) }}></button>
<button onclick={() => { s.set(4) }}></button>
<button onclick={() => { s.set(5); say(() => d); s.set(6) }}></button>

{say(() => d)}
