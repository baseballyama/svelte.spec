<script>
	import { say, stores, objects } from './data.js';
	const [a, b] = stores;
	say(() => ($a = 2));
	say(() => $a);
</script>

<button onclick={() => { say(() => ($a = 'text')); say(() => ($a = null)); say(() => ($a = undefined)); say(() => ($a = true)); say(() => ($a = 3n)); say(() => ($a = objects[0])); say(() => ($a = NaN)); say(() => $a); }}></button>
<button onclick={() => { say(() => ($a = ($b = 5))); say(() => ($b = (($a = 6), $a))); say(() => $b); }}></button>
<button onclick={() => { say(() => ($a = objects[0].y.z)); say(() => $a); }}></button>
