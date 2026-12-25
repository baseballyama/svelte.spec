<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<slot />
{#if e}<p><slot name="a">b</slot></p>{/if}
<Child><slot name="b" slot="s" /></Child>
<!-- svelte-ignore slot_element_deprecated -->
<slot name="c" />
<div><template shadowrootmode="open"><slot></slot></template></div>
