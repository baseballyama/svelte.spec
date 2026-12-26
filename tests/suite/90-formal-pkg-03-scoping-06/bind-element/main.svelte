<script>
	import { say, stores } from './data.js';
	const [a, b] = stores;
	say(() => ($a, $b, 'script'));
	$effect(() => {
		say(() => $a);
	});
	$effect(() => {
		say(() => $b.o.y);
	});
</script>

<input bind:value={$a} />
<input bind:value={$b.o.y} />
