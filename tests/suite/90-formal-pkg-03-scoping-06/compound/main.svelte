<script>
	import { say, stores, objects } from './data.js';
	const [a, b, c] = stores;

</script>

<button onclick={() => { say(() => ($a += 2)); say(() => ($a -= 10)); say(() => ($a *= -4)); say(() => $a); }}></button>
<button onclick={() => { say(() => ($a += ($a = 100))); say(() => ($a *= (($b = 'y'), 2))); }}></button>
<button onclick={() => { say(() => ($b += 1)); say(() => ($a += '1')); say(() => ($b -= 1)); }}></button>
<button onclick={() => { say(() => ($c *= 4n)); say(() => ($c += 1)); say(() => $c); }}></button>
