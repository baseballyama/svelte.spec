<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
	function g() {
		let onclick = f;
		return onclick;
	}
</script>

<button {onclick}>a</button>
