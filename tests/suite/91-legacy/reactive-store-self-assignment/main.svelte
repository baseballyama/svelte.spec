<script>
	import { writable } from 'svelte/store';
	const foo = writable([]);
	$: bar = $foo;
	function go() {
		$foo.push(42);
		$foo = $foo;
	}
</script>

<button on:click={go}>go</button>
<p>{JSON.stringify(bar)}</p>
