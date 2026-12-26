<script>
	import Child from './Child1.svelte';
	import { s } from './stores.js';
	let a = 1;
	let n = 0;
	function f() {
		a++;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, b);
	$: b = a + 1;
	$: console.log(2, a);
	$: {
		f();
		$s = a;
		console.log(3, $s);
	}
	console.log(4, b);
	a += 5;
	$: console.log(5, 0);
	console.log(6, a);
</script>

<p>{t()}</p>
<i>{a}</i>
<i>{b}</i>
<i>{$s}</i>
<Child p={b} q={a} />
