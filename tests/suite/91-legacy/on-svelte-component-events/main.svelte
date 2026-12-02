<script>
	import Foo from './Foo.svelte';
	import Bar from './Bar.svelte';
	let x = true;
	let selected;
</script>

<svelte:component this={x ? Foo : Bar} on:select={(e) => (selected = e.detail.id)} />
<button on:click={() => (x = !x)}>swap</button>
<p>{selected}</p>
