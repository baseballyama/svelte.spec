<script>
	import Child from './Child.svelte';
	function f() {}
</script>

<Child {@attach (f, f)} />
<div {@attach f, f}></div>
