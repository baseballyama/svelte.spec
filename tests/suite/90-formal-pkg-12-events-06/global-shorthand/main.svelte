<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<button {onclick}>a</button>
<button { onclick }>a</button>
<div><button onclick={onclick}>a</button></div>
<svelte:element this={'b'} {onfoo}>a</svelte:element>
