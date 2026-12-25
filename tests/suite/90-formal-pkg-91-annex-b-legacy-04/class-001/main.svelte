<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { make } from './data.js';
	const data = make();
	class C {
		static n = 6;
		static p = data.C.p;
	}
	let c = 8;
	function get0() {
		return (c ? C.p.q : c);
	}
	$: console.log(0, c);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, C.p.q)}</i>
<i>{s(1, get0())}</i>
<button on:click={() => { c = c + 5; }}>x</button>
