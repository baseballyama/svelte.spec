<script>
	import { untrack } from 'svelte';

	let a = $state.raw();
	let b = $state.raw();

	function act(name, value) {
		untrack(() => console.log(name + ' ' + (value() === document.body)));
	}
	const use = (node, [name, value]) => act(name, value);
</script>

<svelte:body use:use={['use before', () => a]} {@attach () => act('attach before', () => a)} bind:this={a} use:use={['use after', () => a]} {@attach () => act('attach after', () => a)} />
