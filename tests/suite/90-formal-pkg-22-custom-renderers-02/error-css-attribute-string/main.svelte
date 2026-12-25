<svelte:options css="injected" />
<script>
	import { fade } from 'svelte/transition';
	import { flip } from 'svelte/animate';
	import Child from './Child.svelte';
	export let v = '', w = 0, node = undefined, xs = [1];
	function f() {}
</script>
<box class="a"></box>
<style>.a { color: red; }</style>
