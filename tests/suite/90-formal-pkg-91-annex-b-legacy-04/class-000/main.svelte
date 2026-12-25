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
		static m = 8;
	}
	var c = 4;
	function get0() {
		return C.n;
	}
	function run0() {
		C.n = C.n + 4;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, C.n)}</i>
<i>{s(1, get0())}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { c = c + 1; }}>x</button>
