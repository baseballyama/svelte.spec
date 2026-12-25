<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<slot slot="a" />
<p><slot name="b" slot={e} /></p>
<Child>
	<slot name="c" slot="s" />
	<slot name="d" slot="s" />
	<slot name="e" slot={e} />
	<slot name="f" slot />
	<slot name="g" slot="default" />
	<slot name="h" slot="default" />
	<p slot="s">a</p>
	<div><slot name="i" slot="s" /></div>
</Child>
<Child>{#snippet t()}<slot name="j" slot={e} />{/snippet}</Child>
