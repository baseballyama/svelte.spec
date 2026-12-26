<script>
	import { say, stores, objects } from './data.js';
	const [a] = stores;
	$effect(() => {
		say(() => $a);
	});
</script>

<button onclick={() => { say(() => ($a.x = 5)); say(() => $a); }}></button>
<button onclick={() => { say(() => ($a.o.y += $a.x)); say(() => $a.l[1]--); say(() => ++$a.x); }}></button>
<button onclick={() => { say(() => ($a.o.z ??= 'new')); say(() => ($a.l[0] &&= null)); }}></button>
<button onclick={() => { say(() => ($a.missing.y = 1)); say(() => ($a.x.y = 1)); say(() => $a); }}></button>
