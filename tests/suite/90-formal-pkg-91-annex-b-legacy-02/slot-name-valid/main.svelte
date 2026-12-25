<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<slot />
<slot name="Default" />
<slot name=" default" />
<slot name="default2" />
<slot name="" />
<slot name=a />
