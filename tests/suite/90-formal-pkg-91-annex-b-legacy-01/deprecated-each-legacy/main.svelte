<script>
	import Child from './Child.svelte';
	let c = 'p';
	let v;
	function f() {}
	function act() {}
	function trans() {
		return {};
	}
</script>

<p on:foo={f} on:bar={f}>a</p>
<div><span on:baz>a</span></div>
<Child on:foo />
