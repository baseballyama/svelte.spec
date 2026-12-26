<script>
	import { say, stores, objects } from './data.js';
	const [a, b] = stores;
	$effect(() => {
		say(() => 'effect');
		($a.x = $b);
	});
</script>

<button onclick={() => { stores[0].set(objects[1]); }}></button>
<button onclick={() => { stores[1].set(2); }}></button>
<button onclick={() => { say(() => $a); }}></button>
