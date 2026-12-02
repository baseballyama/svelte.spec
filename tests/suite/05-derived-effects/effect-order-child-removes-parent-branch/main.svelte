<script>
	import A from './A.svelte';

	let object = $state();
	let closed = $state(false);

	function open() {
		object = { boolean: true };
	}
	function close() {
		object = undefined;
	}
</script>

<button onclick={open}>open</button>
<button onclick={() => (closed = true)}>close</button>

{#if object}
	<A {closed} {close} boolean={object.boolean} />
{/if}
