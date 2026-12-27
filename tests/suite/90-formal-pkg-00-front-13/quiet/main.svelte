<script module>
	export const constant = 1;
	class M {}
	new M();
</script>

<script>
	import Child from './C.svelte';

	let { a, b = $bindable() } = $props();
	let count = $state(0);
	let double = $derived(count * 2);
	let fixed = 1;
	class A {}
	const read = () => [count, a, double, new A()];
	b;
</script>

<!-- svelte-ignore await_waterfall -->
<button onclick={() => count++} class="x{fixed}">{count}{double}{a}{constant}{read()}</button>
<Child {a} b={a} c="x" /><br /><img src="a.png" alt="a" />
{#if a}{count}{/if}
<svelte:element this={a} />
<p>‎‏</p>
