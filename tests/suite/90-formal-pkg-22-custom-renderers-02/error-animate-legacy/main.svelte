<script>
	import { fade } from 'svelte/transition';
	import { flip } from 'svelte/animate';
	import Child from './Child.svelte';
	export let v = '', w = 0, node = undefined, xs = [1];
	function f() {}
</script>
<box>{#each xs as x (x)}<b animate:flip={{ duration: 1 }}>{x}</b>{/each}</box>
