<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	class C {
		static n = 1;
		static m = 5;
	}
	let c = 2;
	function get0(x) {
		return x.m + c;
	}
	$: console.log(0, c);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, C.m)}</i>
<i>{s(1, get0(C))}</i>
<button on:click={() => { c = c + 8; }}>x</button>
