<script>
	import C from './C.svelte';
	let x = true;
</script>

<C>{#if x}<p slot="a">x</p>{/if}</C>
