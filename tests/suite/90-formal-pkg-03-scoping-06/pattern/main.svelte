<script>
	import { say, stores, objects } from './data.js';
	const [a, b, c] = stores;
	let t = undefined;
	let other = objects[4];
</script>

<button onclick={() => { say(() => ([$b, , $a, ...$c] = objects[0])); say(() => $c); }}></button>
<button onclick={() => { say(() => ({ x: $c, y: [$a = 'default', { p: $b }], ...$a } = objects[1])); say(() => $a); }}></button>
<button onclick={() => { ([$a, t = $a, other.q, $b = 'unused'] = objects[0]); say(() => t); say(() => objects[4]); }}></button>
<button onclick={() => { ({ none: $a = 8, x: $b, none: $c = ($a) } = objects[1]); }}></button>
<button onclick={() => { say(() => ([$a] = null)); say(() => ({ x: $a } = undefined)); }}></button>
