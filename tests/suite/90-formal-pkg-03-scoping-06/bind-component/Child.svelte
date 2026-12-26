<script>
	import { say, objects } from './data.js';
	let { p = $bindable(), q = $bindable() } = $props();
</script>

<button onclick={() => { say(() => (p = 5)); say(() => p); }}></button>
<button onclick={() => { say(() => (p += 1)); say(() => p++); }}></button>
<button onclick={() => { say(() => (q = 7)); say(() => q); }}></button>
