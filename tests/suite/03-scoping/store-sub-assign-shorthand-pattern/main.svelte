<script>
	import { writable } from 'svelte/store';
	let a = writable('init-a');
	let b = writable('init-b');
	let c = writable('init-c');
	let obj = { a: 'A', $b: 'B', c: 'C' };
	({ a: $a, $b } = obj);
	({ $c } = obj);
</script>

<p>{$a}|{$b}|{String($c)}</p>
