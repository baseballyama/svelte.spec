<script>
	import Nested from './Nested.svelte';
	let visible = false;

	function foo(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button on:click={() => (visible = !visible)}>toggle</button>

<Nested {visible}>
	<p transition:foo>slotted</p>
</Nested>
