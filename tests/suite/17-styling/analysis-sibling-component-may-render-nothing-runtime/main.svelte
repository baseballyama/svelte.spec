<script>
	import C from './C.svelte';
	let x = $state(true);
</script>

<div><span class="s"></span>{#if x}<C><i></i></C>{:else}<b></b>{/if}<p class="a">x</p></div>

<style>
	.s + p.a { color: red; }
</style>
