<script module>
	import { tick } from 'svelte';
	let a = 0;
	let b = { n: 0 };
	let c = 0;
	let d = 0;
	const e = 1;
	export function set() {
		b.n = 1;
		c = 1;
		d = 1;
	}
</script>

<script>
	let x;
	let c = 1;
	$: x = [a, b, c, e, tick, ((d) => d)(1)];
	{
		let a = 1;
		a = 2;
	}
</script>

{x}
