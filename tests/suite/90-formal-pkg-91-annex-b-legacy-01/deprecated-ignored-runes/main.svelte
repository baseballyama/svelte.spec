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

<!-- svelte-ignore event_directive_deprecated -->
<p on:foo={f}>a</p>
<p on:bar={f}>a</p>
