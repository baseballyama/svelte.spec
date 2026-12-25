<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

{#snippet s()}<p slot="a">b</p><i slot="a">c</i>{/snippet}
<x-y><p slot={e}>b</p><div><p slot="a">b</p><p slot>c</p></div></x-y>
<b is="x-y"><i slot="{e}">b</i></b>
<svelte:element this={'p'}>{#if e}<p slot={e}>b</p>{/if}</svelte:element>
<Child><x-y><p slot="a">b</p></x-y></Child>
<Child slot="a" />
<div><Child slot={e} /></div>
<Child><div><Child slot="a" /></div></Child>
