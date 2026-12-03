<script>
	import Foo from './Foo.svelte';
	import Bar from './Bar.svelte';
	let C = Foo;
	let ref;
</script>

<svelte:component this={C} bind:this={ref} />
<p>{ref?.name}</p>
<button on:click={() => (C = C === Foo ? Bar : Foo)}>switch</button>
