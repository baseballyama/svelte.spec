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
		static m = 7;
	}
	var c = 3;
	function get0() {
		return c;
	}
	function run0() {
		C.n = C.n + 8;
	}
	function run1() {
		c = c + 9;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, C.m)}</i>
<i>{s(1, get0())}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
