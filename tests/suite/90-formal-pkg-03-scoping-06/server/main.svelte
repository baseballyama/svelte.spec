<script>
	import { say, stores, objects } from './data.js';
	import Child from './Child.svelte';
	const [a, b, c] = stores;
	say(() => $a);
	say(() => ($a = 5));
	say(() => ($a += 2));
	say(() => $a++);
	say(() => ($b.x = 'w'));
	say(() => $b);
	say(() => ([$c, $a] = objects[1]));
</script>

{say(() => $a)}
<Child />
{(stores[0].set(50), say(() => $a))}
<Child />
{say(() => $c)}
