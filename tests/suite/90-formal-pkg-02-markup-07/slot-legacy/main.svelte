<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<slot name="a" className="a" />
<div shadowrootmode="open"></div><slot name="b"></slot>
<C shadowrootmode="open"><slot name="c"></slot></C>
<slot name="d" shadowrootmode="open"></slot>
