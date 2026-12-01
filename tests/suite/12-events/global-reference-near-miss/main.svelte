<script>
	import Child from './Child.svelte';
	let { onclick } = $props();
	function onkeydown() {}
</script>

<button {onclick} {onkeydown} onkeyup={onkeydown}>x</button>
<Child {onfocus} />
