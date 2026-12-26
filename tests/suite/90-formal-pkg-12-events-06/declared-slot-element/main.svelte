<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<slot {onclick} />
<slot name="a" onkeydown={onkeydown} />
