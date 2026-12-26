<script>
	import { say, stores, objects } from './data.js';
	const [a, b, c] = stores;

</script>

<button onclick={() => { say(() => ($a ||= 7)); say(() => ($a &&= null)); say(() => ($a ??= 0)); say(() => $a); }}></button>
<button onclick={() => { say(() => ($b ||= (say(() => 'not run'), 8))); say(() => ($b ??= (say(() => 'not run'), 8))); say(() => $b); }}></button>
<button onclick={() => { say(() => ($c &&= (say(() => 'not run'), 8))); say(() => $c); say(() => ($c ??= 0)); say(() => ($c ??= 4)); say(() => ($c &&= 4)); say(() => $c); }}></button>
