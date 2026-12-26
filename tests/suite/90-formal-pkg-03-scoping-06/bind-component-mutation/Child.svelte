<script>
	import { say, objects } from './data.js';
	let { p = $bindable(), q = $bindable(), r = $bindable() } = $props();
</script>

<button onclick={() => { say(() => (p.x = 5)); }}></button>
<button onclick={() => { say(() => p.o.y++); }}></button>
<button onclick={() => { say(() => (p.l[1] -= 1)); say(() => p); }}></button>
<button onclick={() => { say(() => (q.x = 9)); say(() => q); }}></button>
<button onclick={() => { say(() => (r.y = 8)); say(() => r); }}></button>
