<script>
	import { say, custom, logged, objects } from './stores.js';
	const s = custom(0, { init: 0 });
</script>

<button onclick={() => { s.set(1) }}></button>
<button onclick={() => { s.set(1) }}></button>
<button onclick={() => { s.set("a") }}></button>
<button onclick={() => { s.set("a") }}></button>
<button onclick={() => { s.set(NaN) }}></button>
<button onclick={() => { s.set(NaN) }}></button>
<button onclick={() => { s.set(objects[7]) }}></button>
<button onclick={() => { s.set(objects[7]) }}></button>
<button onclick={() => { s.set(null) }}></button>
<button onclick={() => { s.set(null) }}></button>
<button onclick={() => { s.set(undefined) }}></button>
<button onclick={() => { s.set(undefined) }}></button>
<button onclick={() => { s.set(true) }}></button>
<button onclick={() => { s.set(true) }}></button>

{say(() => $s)}
