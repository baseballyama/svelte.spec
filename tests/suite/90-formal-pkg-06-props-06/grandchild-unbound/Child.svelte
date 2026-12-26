<script>
	import Grandchild from './Grandchild.svelte';

	let { value = $bindable() } = $props();
	let grandchild;
	$effect(() => { console.log([1, value.a.n ?? 'undefined']); });

	export const ops = {  };
	export const now = () => value.a.n;
	export const inner = () => grandchild.ops;
</script>

<Grandchild bind:this={grandchild} bind:value />
