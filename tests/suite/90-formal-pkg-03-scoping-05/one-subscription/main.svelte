<script>
	import { say, custom, logged, objects } from './stores.js';
	const s = logged(0, 1);
	const d = $derived($s);
	say(() => $s);
	$effect(() => {
		say(() => $s);
		say(() => d);
	});
	$effect(() => {
		say(() => $s);
	});
</script>

<button onclick={() => { say(() => $s) }}></button>
<button onclick={() => { s.set(2) }}></button>


