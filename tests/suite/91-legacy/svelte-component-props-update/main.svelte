<script>
	import Foo from './Foo.svelte';
	import Bar from './Bar.svelte';
	let x = 0;
</script>

<svelte:component this={x ? Foo : Bar} {x} />
<button on:click={() => x++}>inc</button>
