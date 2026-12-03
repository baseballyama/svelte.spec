<script>
	import { writable } from 'svelte/store';
	const n = writable('x');
	const z = writable(0);
	const o = writable('o');
	const t = writable('t');
	const f = writable('');
</script>

<button
	onclick={() =>
		console.log([($n ??= 'y'), ($z &&= 1), ($o ||= 'p'), ($t &&= 'u'), ($f ||= 'v')])}>go</button
>
<p>{$n} {$z} {$o} {$t} {$f}</p>
