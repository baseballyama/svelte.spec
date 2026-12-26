<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<Child>{#each [f] as g}{#if g}<p><button onclick>a</button></p>{/if}{/each}</Child>
