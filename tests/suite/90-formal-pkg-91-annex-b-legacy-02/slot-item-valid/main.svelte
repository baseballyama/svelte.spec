<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<slot a="b" {e} {...v} let:x />
<slot name="s" onclick={f} />
