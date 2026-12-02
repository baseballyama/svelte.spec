<script>
	import { writable } from 'svelte/store';
	let store = $state();
</script>

<button onclick={() => (store = writable(0))}>set new store</button>
<button onclick={() => $store++}>incr</button>
<pre>{$store}</pre>
